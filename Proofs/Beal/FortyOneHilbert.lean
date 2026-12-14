module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-! # Recovering a norm from a carry cocycle

Let a finite Galois extension contain a root of an irreducible binomial of
prime degree p. Suppose the stabilizer of the root is the kernel of a
character with values in ℤ/p. If the carry cocycle of b is a coboundary,
then b is a norm from the degree-p field. Hilbert 90 first normalizes the
cochain on the stabilizer. Its value above 1 then gives the desired element.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneHilbert
open Polynomial
open scoped BigOperators
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

variable {F M : Type*} [Field F] [Field M] [Algebra F M]
  [FiniteDimensional F M] [IsGalois F M]

omit [IsGalois F M] in
/-- Hilbert 90 for a subgroup of the automorphism group, using linear
independence to find a nonzero weighted sum of conjugates. -/
private theorem normalize (H : Subgroup Gal(M/F)) (f : Gal(M/F) → M)
    (hn : ∀ σ, f σ ≠ 0) (hf : ∀ σ ∈ H, ∀ τ, f σ * σ (f τ) = f (σ * τ)) :
    ∃ y : M, y ≠ 0 ∧ ∀ σ ∈ H, f σ * σ y = y := by
  classical
  let V (x : M) := ∑ τ : H, f τ.val * τ.val x
  have nonzero : ∃ x, V x ≠ 0 := by
    by_contra! h
    have li : LinearIndependent M (fun τ : H => (τ.val : M → M)) :=
      LinearIndependent.comp (linearIndependent_monoidHom M M)
        (fun τ : H => (τ.val : M →* M))
        (fun x y e => Subtype.ext (AlgEquiv.ext (fun a => DFunLike.congr_fun e a)))
    have all := Fintype.linearIndependent_iff.mp li (fun τ => f τ.val) (by
      funext x
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h x)
    exact hn _ (all 1)
  obtain ⟨x,hx⟩ := nonzero
  refine ⟨V x, hx, ?_⟩
  intro σ hσ
  simp only [V, map_sum, map_mul, Finset.mul_sum, ← mul_assoc, hf σ hσ]
  exact Fintype.sum_equiv (Equiv.mulLeft (⟨σ,hσ⟩ : H)) _ _ (fun _ => rfl)

variable {p : ℕ} [Fact p.Prime]

omit [FiniteDimensional F M] [IsGalois F M] in
private theorem power (k : Gal(M/F) → ZMod p) (hk : ∀ σ τ, k (σ*τ) = k σ + k τ)
    (σ : Gal(M/F)) (n : ℕ) : k (σ^n) = n * k σ := by
  induction n with
  | zero =>
    have h := hk 1 1
    rw [one_mul] at h
    simpa only [pow_zero, Nat.cast_zero, zero_mul] using (left_eq_add.mp h)
  | succ n ih => rw [pow_succ, hk, ih, Nat.cast_succ, add_mul, one_mul]

private theorem exists_lift {a : F} (hi : Irreducible (X^p-C a))
    (α : M) (ha : α^p = algebraMap F M a)
    (k : Gal(M/F) → ZMod p) (hk : ∀ σ τ, k (σ*τ) = k σ + k τ)
    (ker : ∀ σ, k σ = 0 ↔ σ α = α) : ∃ σ, k σ = 1 := by
  have hp : Nat.Prime p := Fact.out
  have nonzero : ∃ τ, k τ ≠ 0 := by
    by_contra! h
    obtain ⟨x,hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) α).mpr
      (fun τ => (ker τ).mp (h τ))
    have root : aeval α (X^p-C a) = 0 := by simp [ha]
    have hm := minpoly.eq_of_irreducible_of_monic hi root (monic_X_pow_sub_C a hp.ne_zero)
    rw [← hx, minpoly.eq_X_sub_C_of_algebraMap_inj x (algebraMap F M).injective] at hm
    have deg := congrArg natDegree hm
    rw [natDegree_X_pow_sub_C, natDegree_X_sub_C] at deg
    exact hp.ne_one deg
  obtain ⟨τ,hτ⟩ := nonzero
  exact ⟨τ^(k τ)⁻¹.val, by rw [power k hk, ZMod.natCast_zmod_val, inv_mul_cancel₀ hτ]⟩

omit [IsGalois F M] in
private theorem adjusted (b : M) (k : Gal(M/F) → ZMod p)
    (hk : ∀ σ τ, k (σ*τ) = k σ + k τ) (f : Gal(M/F) → M) (hn : ∀ σ, f σ ≠ 0)
    (hf : ∀ σ τ, f σ * σ (f τ) = b ^ (((k σ).val + (k τ).val) / p) * f (σ*τ)) :
    ∃ g : Gal(M/F) → M, (∀ σ, k σ = 0 → g σ = 1) ∧
      (∀ σ τ, g σ * σ (g τ) = b ^ (((k σ).val + (k τ).val) / p) * g (σ*τ)) := by
  let χ : Gal(M/F) →* Multiplicative (ZMod p) := {
    toFun σ := Multiplicative.ofAdd (k σ)
    map_one' := congrArg Multiplicative.ofAdd (by simpa using hk 1 1)
    map_mul' σ τ := congrArg Multiplicative.ofAdd (hk σ τ) }
  obtain ⟨y,hy,fix⟩ := normalize χ.ker f hn (by
    intro σ hσ τ
    have zero : k σ = 0 := hσ
    rw [hf, zero, ZMod.val_zero, zero_add, Nat.div_eq_of_lt (k τ).val_lt, pow_zero, one_mul])
  refine ⟨fun σ => f σ * σ y / y, fun σ hσ => (div_eq_one_iff_eq hy).mpr (fix σ hσ), ?_⟩
  intro σ τ
  have hyn : σ y ≠ 0 := (map_ne_zero σ).mpr hy
  dsimp only
  rw [map_div₀, map_mul, AlgEquiv.mul_apply]
  field_simp
  linear_combination σ (τ y) * hf σ τ

omit [FiniteDimensional F M] [IsGalois F M] in
private theorem invariant (b : M) (k : Gal(M/F) → ZMod p)
    (hk : ∀ σ τ, k (σ*τ) = k σ + k τ) (g : Gal(M/F) → M)
    (h0 : ∀ σ, k σ = 0 → g σ = 1)
    (hg : ∀ σ τ, g σ * σ (g τ) = b ^ (((k σ).val + (k τ).val) / p) * g (σ*τ))
    (σ τ : Gal(M/F)) (hτ : k τ = 0) : τ (g σ) = g σ := by
  have shift : ∀ u, k u = 0 → g (σ*u) = g σ := by
    intro u hu
    have h := hg σ u
    rw [h0 u hu, map_one, mul_one, hu, ZMod.val_zero, add_zero, Nat.div_eq_of_lt (k σ).val_lt,
      pow_zero, one_mul] at h
    exact h.symm
  have hs : k (σ⁻¹ * (τ*σ)) = 0 := by
    rw [hk, hk τ, hτ, zero_add, ← hk, inv_mul_cancel]
    simpa using hk 1 1
  have h := hg τ σ
  rw [h0 τ hτ, one_mul, hτ, ZMod.val_zero, zero_add, Nat.div_eq_of_lt (k σ).val_lt,
    pow_zero, one_mul] at h
  exact h.trans (by simpa using shift _ hs)

omit [FiniteDimensional F M] [IsGalois F M] in
private theorem cyclic_product (b : M) (k : Gal(M/F) → ZMod p)
    (hk : ∀ σ τ, k (σ*τ) = k σ + k τ) (g : Gal(M/F) → M)
    (h0 : ∀ σ, k σ = 0 → g σ = 1)
    (hg : ∀ σ τ, g σ * σ (g τ) = b ^ (((k σ).val + (k τ).val) / p) * g (σ*τ))
    (σ : Gal(M/F)) (hs : k σ = 1) : ∏ i : Fin p, (σ ^ i.val) (g σ) = b := by
  have hp : Nat.Prime p := Fact.out
  have hpow (n : ℕ) : k (σ^n) = n := by rw [power k hk, hs, mul_one]
  have step (n : ℕ) (hn : n < p) :
      g (σ^n) * (σ^n) (g σ) = b^((n+1)/p) * g (σ^(n+1)) := by
    rw [hg, hpow, hs, ZMod.val_natCast_of_lt hn, ZMod.val_one, pow_succ]
  have accum (n : ℕ) (hn : n < p) : ∏ i ∈ Finset.range n, (σ ^ i) (g σ) = g (σ^n) := by
    induction n with
    | zero =>
      rw [Finset.prod_range_zero, h0 _ (by rw [hpow, Nat.cast_zero])]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih (by omega), step _ (by omega), Nat.div_eq_of_lt hn,
        pow_zero, one_mul]
  have pos := hp.pos
  rw [Fin.prod_univ_eq_prod_range (fun i => (σ ^ i) (g σ)),
    show Finset.range p = Finset.range (p-1+1) by rw [Nat.sub_add_cancel pos],
    Finset.prod_range_succ, accum _ (by omega), step _ (by omega), Nat.sub_add_cancel pos,
    Nat.div_self pos, pow_one, h0 _ (by rw [hpow, ZMod.natCast_self]), mul_one]

private theorem descends {L : Type*} [Field L] [Algebra F L]
    (ι : L →ₐ[F] M) (β : L) (x : M) (h : ∀ τ : Gal(M/F), τ (ι β) = ι β → τ x = x) :
    ∃ v : L, ι v = x := by
  change x ∈ ι.fieldRange
  rw [← IsGalois.fixedField_fixingSubgroup ι.fieldRange, IntermediateField.mem_fixedField_iff]
  intro τ hτ
  exact h τ ((IntermediateField.mem_fixingSubgroup_iff _ τ).mp hτ _ ⟨β, rfl⟩)

omit [FiniteDimensional F M] in
private theorem norm_orbit {L : Type*} [Field L] [Algebra F L] [FiniteDimensional F L]
    (hr : Module.finrank F L = p) (ι : L →ₐ[F] M) (β : L)
    (k : Gal(M/F) → ZMod p) (hk : ∀ σ τ, k (σ*τ) = k σ + k τ)
    (ker : ∀ τ, k τ = 0 ↔ τ (ι β) = ι β) (σ : Gal(M/F)) (hs : k σ = 1) (v : L) :
    algebraMap F M (Algebra.norm F v) = ∏ i : Fin p, (σ ^ i.val) (ι v) := by
  classical
  let E := AlgebraicClosure M
  let ρ := IsScalarTower.toAlgHom F M E
  have : Algebra.IsSeparable F L := Algebra.IsSeparable.of_algHom F M ι
  let enum (i : Fin p) : L →ₐ[F] E := ρ.comp ((σ ^ i.val).toAlgHom.comp ι)
  have inj : Function.Injective enum := by
    intro i j e
    have h : (σ ^ i.val) (ι β) = (σ ^ j.val) (ι β) := ρ.injective (DFunLike.congr_fun e β)
    have same : k ((σ ^ j.val)⁻¹ * (σ ^ i.val)) = 0 := by
      apply (ker _).mpr
      rw [AlgEquiv.mul_apply, h, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    have zero : k ((σ ^ j.val)⁻¹ * (σ ^ j.val)) = 0 := by
      rw [inv_mul_cancel]
      simpa using hk 1 1
    rw [hk] at same zero
    have kv := add_left_cancel (same.trans zero.symm)
    rw [power k hk, power k hk, hs, mul_one, mul_one] at kv
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] using
      congrArg ZMod.val kv
  have card : Fintype.card (Fin p) = Fintype.card (L →ₐ[F] E) := by
    apply le_antisymm (Fintype.card_le_of_injective enum inj)
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact (card_algHom_le_finrank F L E).trans_eq hr
  let e := Equiv.ofBijective enum ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,card⟩)
  apply (algebraMap M E).injective
  rw [← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings, map_prod]
  exact (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm

/-- Recover a norm for any prime degree. The splitting field need only
contain a chosen root and have the indicated stabilizer character. -/
theorem recover_prime {a b : F} (hi : Irreducible (X^p - C a))
    (α : M) (ha : α^p = algebraMap F M a)
    (k : Gal(M/F) → ZMod p) (hk : ∀ σ τ, k (σ*τ) = k σ + k τ)
    (ker : ∀ σ, k σ = 0 ↔ σ α = α)
    (f : Gal(M/F) → M) (hn : ∀ σ, f σ ≠ 0)
    (hf : ∀ σ τ, f σ * σ (f τ) = (algebraMap F M b) ^
      (((k σ).val + (k τ).val) / p) * f (σ*τ)) :
    ∃ v : AdjoinRoot (X^p - C a), Algebra.norm F v = b := by
  have : Fact (Irreducible (X^p - C a)) := ⟨hi⟩
  let A := AdjoinRoot (X^p - C a)
  let β : A := AdjoinRoot.root _
  have : FiniteDimensional F A := (AdjoinRoot.powerBasis hi.ne_zero).finite
  have hr : Module.finrank F A = p := by
    rw [show Module.finrank F A = _ from finrank_quotient_span_eq_natDegree,
      natDegree_X_pow_sub_C]
  let ι : A →ₐ[F] M := AdjoinRoot.liftAlgHom (X^p - C a) (Algebra.ofId F M) α (by
    simp [ha])
  have hβ : ι β = α := AdjoinRoot.liftAlgHom_root _ _ _ _
  obtain ⟨σ,hs⟩ := exists_lift hi α ha k hk ker
  obtain ⟨g,h0,hg⟩ := adjusted (algebraMap F M b) k hk f hn hf
  obtain ⟨v,hv⟩ := descends ι β (g σ) (by
    intro τ hτ
    rw [hβ] at hτ
    exact invariant _ k hk g h0 hg σ τ ((ker τ).mpr hτ))
  refine ⟨v, (algebraMap F M).injective ?_⟩
  have hker : ∀ τ, k τ = 0 ↔ τ (ι β) = ι β := by rw [hβ]; exact ker
  rw [norm_orbit hr ι β k hk hker σ hs v, hv]
  exact cyclic_product _ k hk g h0 hg σ hs

/-- Specialization to the seventh-degree norm used in the descent. -/
theorem recover {a b : F} (hi : Irreducible (X^7 - C a))
    (α : M) (ha : α^7 = algebraMap F M a)
    (k : Gal(M/F) → ZMod 7) (hk : ∀ σ τ, k (σ*τ) = k σ + k τ)
    (ker : ∀ σ, k σ = 0 ↔ σ α = α)
    (f : Gal(M/F) → M) (hn : ∀ σ, f σ ≠ 0)
    (hf : ∀ σ τ, f σ * σ (f τ) = (algebraMap F M b) ^
      (((k σ).val + (k τ).val) / 7) * f (σ*τ)) :
    ∃ v : AdjoinRoot (X^7 - C a), Algebra.norm F v = b := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact recover_prime hi α ha k hk ker f hn hf

#print axioms recover_prime
#print axioms recover

end
end Proofs.Beal.FortyOneHilbert
