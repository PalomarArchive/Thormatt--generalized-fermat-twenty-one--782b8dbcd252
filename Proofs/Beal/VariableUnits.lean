module

public import Proofs.Beal.VariableRealUnit
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Tactic

/-! # Circular unit detection without a trace polynomial

The real units are obtained by taking the relative norm of the association
between ζ−1 and ζⁿ−1. Independent residues of the resulting units modulo
q-th powers give a complete set of generators by Dirichlet's theorem.
-/

@[expose] public section
namespace Proofs.Beal.VariableUnits

open NumberField NumberField.InfinitePlace VariableRealFactor VariableRealUnit
noncomputable section
set_option maxHeartbeats 800000

abbrev J (p : ℕ) := Fin ((p-1)/2-1)
abbrev Word (p q : ℕ) := J p → ZMod q

variable {K : Type*} [Field K] [NumberField K] {p q : ℕ}

section Circular

variable [hp : Fact p.Prime] {z : K} (hz : IsPrimitiveRoot z p)

theorem coprime_index (i : J p) : (i.val+2).Coprime p := by
  apply Nat.Coprime.symm
  apply hp.out.coprime_iff_not_dvd.mpr
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := i.isLt; unfold J at i; omega)

theorem associated_delta (i : J p) :
    Associated (delta hz) (delta (hz.pow_of_coprime (i.val+2) (coprime_index i))) :=
  (IsCyclotomicExtension.Rat.associated_sub_one_of_isPrimitiveRoot p hz
    (hz.pow_of_coprime (i.val+2) (coprime_index i))).map (Algebra.intNorm (O K) (𝓞 K))

/-- The unit with exponent n = i+2, the norm of (ζⁿ−1)/(ζ−1). -/
def circular (i : J p) : (O K)ˣ := (associated_delta hz i).choose

theorem circular_spec (i : J p) :
    delta hz * (circular hz i : O K) =
      delta (hz.pow_of_coprime (i.val+2) (coprime_index i)) :=
  (associated_delta hz i).choose_spec

def embed (K : Type*) [Field K] [NumberField K] : O K →ₐ[ℤ] (𝓞 K) :=
  (algebraMap (O K) (𝓞 K)).toIntAlgHom

variable [IsCMField K]

theorem circular_embed (i : J p) :
    (2 - (hz.toInteger + hz.toInteger^(p-1))) * embed K (circular hz i : O K) =
      2 - (hz.toInteger^(i.val+2) + (hz.toInteger^(p-1))^(i.val+2)) := by
  have he := congrArg (algebraMap (O K) K) (circular_spec hz i)
  rw [map_mul,map_delta,map_delta] at he
  have hi : z^(p-1) = z⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,Nat.sub_add_cancel hp.out.one_le,hz.pow_eq_one]
  apply RingOfIntegers.ext
  change (2 - (z+z^(p-1))) * algebraMap (O K) K (circular hz i : O K) =
    2 - (z^(i.val+2) + (z^(p-1))^(i.val+2))
  rwa [hi,inv_pow]

theorem unitRank [IsCyclotomicExtension {p} ℚ K] : Units.rank (F K) = (p-1)/2-1 := by
  rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, ← IsTotallyReal.finrank]
  have hd := Module.finrank_mul_finrank ℚ (F K) K
  rw [Algebra.IsQuadraticExtension.finrank_eq_two (F K) K,
    IsCyclotomicExtension.Rat.finrank p K,Nat.totient_prime hp.out] at hd
  omega

end Circular

local notation "U" => (O K)ˣ

private theorem torsion_odd (ho : Odd q) (x : Units.torsion (F K)) : (x : U)^q = (x : U) := by
  have hr : 0 < nrRealPlaces (F K) := by
    rw [← IsTotallyReal.finrank]
    exact Module.finrank_pos
  have bound : orderOf (x : U) ≤ 2 := by
    by_contra! hc
    have heq : orderOf (x.1 : F K) = orderOf (x : U) :=
      (orderOf_injective (algebraMap (O K) (F K)).toMonoidHom
        (RingOfIntegers.coe_injective (K := F K)) ((x : U) : O K)).trans orderOf_units
    rw [← heq] at hc
    exact hr.ne' (IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc (IsPrimitiveRoot.orderOf (x.1 : F K)))
  have hp : 0 < orderOf (x : U) := orderOf_pos_iff.2 ((CommGroup.mem_torsion x.1).1 x.2)
  have hd : orderOf (x : U) ∣ 2 := by interval_cases h : orderOf (x : U) <;> decide
  have h₂ := (orderOf_dvd_iff_pow_eq_one).mp hd
  obtain ⟨m,rfl⟩ := ho
  rw [pow_succ,pow_mul,h₂,one_pow,one_mul]

private abbrev CoordSpace (q : ℕ) (K : Type*) [Field K] [NumberField K] :=
  Fin (Units.rank (F K)) → ZMod q

private abbrev DirichletData (K : Type*) [Field K] [NumberField K] :=
  Units.torsion (F K) × (Fin (Units.rank (F K)) → ℤ)

private def expansion (u : U) : DirichletData K :=
  (Units.exist_unique_eq_mul_prod (F K) u).exists.choose

private theorem expansion_spec (u : U) :
    u = (expansion u).1 * ∏ i, Units.fundSystem (F K) i ^ (expansion u).2 i :=
  (Units.exist_unique_eq_mul_prod (F K) u).exists.choose_spec

private theorem expansion_one : expansion (1 : U) = (1, 0) :=
  (Units.exist_unique_eq_mul_prod (F K) 1).unique (expansion_spec 1) (by simp)

private theorem expansion_mul (u v : U) :
    expansion (u*v) = ((expansion u).1 * (expansion v).1, (expansion u).2 + (expansion v).2) := by
  apply (Units.exist_unique_eq_mul_prod (F K) (u*v)).unique (expansion_spec (u*v))
  calc
    u*v = ((expansion u).1 * ∏ i, Units.fundSystem (F K) i ^ (expansion u).2 i) *
        ((expansion v).1 * ∏ i, Units.fundSystem (F K) i ^ (expansion v).2 i) :=
      congrArg₂ (· * ·) (expansion_spec u) (expansion_spec v)
    _ = _ := by simp only [Subgroup.coe_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]; ac_rfl

private def dirichletLog (q : ℕ) : Additive U →+ CoordSpace q K where
  toFun x j := ((expansion x.toMul).2 j : ZMod q)
  map_zero' := by ext j; simp [expansion_one]
  map_add' x y := by ext j; simp [toMul_add, expansion_mul]

private theorem ker_dirichletLog (ho : Odd q) (u : U) (h : dirichletLog q (Additive.ofMul u) = 0) :
    ∃ w : U, u = w^q := by
  let ζ := (expansion u).1
  let m := (expansion u).2
  have hu : u = (ζ : U) * ∏ i, Units.fundSystem (F K) i ^ (m i) := expansion_spec u
  have hd (j) : (q : ℤ) ∣ m j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h j)
  have ht := torsion_odd ho ζ
  refine ⟨ζ * ∏ j, Units.fundSystem (F K) j ^ (m j / q), ?_⟩
  rw [mul_pow, ht, ← Finset.prod_pow]
  conv_lhs => rw [hu]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [← zpow_natCast, ← zpow_mul]
  exact congrArg (fun n : ℤ => Units.fundSystem (F K) j ^ n) (Int.ediv_mul_cancel (hd j)).symm

variable [hp : Fact p.Prime] {z : K} (hz : IsPrimitiveRoot z p)

/-- A product of the circular units with exponents chosen modulo q. -/
def unitWord (e : Word p q) : U := ∏ i, circular hz i ^ (e i).val

private def matrix (e : Word p q) : CoordSpace q K :=
  fun j => ∑ i, e i * dirichletLog q (Additive.ofMul (circular hz i)) j

variable [IsCMField K] [IsCyclotomicExtension {p} ℚ K]

omit [IsCMField K] [IsCyclotomicExtension {p} ℚ K] in
private theorem log_word [NeZero q] (e : Word p q) :
    dirichletLog q (Additive.ofMul (unitWord hz e)) = matrix hz e := by
  ext j
  simp only [unitWord, matrix, ofMul_prod, ofMul_pow, map_sum, map_nsmul, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (e i).val • (dirichletLog q (Additive.ofMul (circular hz i)) j) = _
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- Independent circular unit classes generate all real units modulo q-th powers. -/
theorem representatives (ho : Odd q)
    (independent : ∀ e : Word p q, (∃ w : U, unitWord hz e = w^q) → e = 0)
    (u : U) : ∃ (e : Word p q) (w : U), u = unitWord hz e * w^q := by
  classical
  let : NeZero q := ⟨ho.pos.ne'⟩
  have inj : Function.Injective (matrix hz (q:=q)) := by
    intro e f hef
    have hs : matrix hz (e - f) = 0 := by
      funext j
      change (∑ i, (e i - f i) * _) = 0
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun hef j)
    have hw := ker_dirichletLog ho (unitWord hz (e-f)) ((log_word hz _).trans hs)
    exact sub_eq_zero.mp (independent (e-f) hw)
  have surj : Function.Surjective (matrix hz (q:=q)) := by
    apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, ?_⟩).surjective
    simp [Word, J, CoordSpace, unitRank (p:=p) (K:=K)]
  obtain ⟨e, he⟩ := surj (dirichletLog q (Additive.ofMul u))
  have hd : dirichletLog q (Additive.ofMul (u / unitWord hz e)) = 0 := by
    rw [ofMul_div, map_sub, log_word, he, sub_self]
  obtain ⟨w, hw⟩ := ker_dirichletLog ho _ hd
  exact ⟨e,w,((div_eq_iff_eq_mul).mp hw).trans (mul_comm _ _)⟩

variable [hq : Fact q.Prime]

/-- Test the circular units in the real integer ring. -/
theorem unit_detection (hl : 2 < q)
    (independent : ∀ (e : Word p q) (w : O K) (r : ℤ), ¬ (q:ℤ) ∣ r →
      (q:O K)^2 ∣ (unitWord hz e : O K) * w^q - (r:O K) → e = 0) :
    UnitDetection q K := by
  have basis : ∀ e : Word p q, (∃ v : U, unitWord hz e = v^q) → e = 0 := by
    rintro e ⟨v,hv⟩
    apply independent e (v⁻¹ : U) 1 ((Nat.prime_iff_prime_int.mp hq.out).not_dvd_one)
    rw [hv, Units.val_pow_eq_pow_val, ← mul_pow, Units.mul_inv]
    simp
  intro ε w r hr h
  obtain ⟨e,v,he⟩ := representatives hz (hq.out.odd_of_ne_two hl.ne') basis ε
  have he0 : e = 0 := by
    apply independent e ((v:O K)*w) r hr
    rw [he, Units.val_mul, Units.val_pow_eq_pow_val, mul_assoc] at h
    rw [mul_pow]
    exact h
  exact ⟨v, by simpa [he0, unitWord] using he⟩

/-- The same finite test after embedding in the full cyclotomic field. -/
theorem unit_detection_of_embed (hl : 2 < q)
    (independent : ∀ (e : Word p q) (w : 𝓞 K) (r : ℤ), ¬ (q : ℤ) ∣ r →
      (q : 𝓞 K)^2 ∣ (∏ i, embed K (circular hz i : O K) ^ (e i).val) * w^q - (r : 𝓞 K) →
      e = 0) : UnitDetection q K := by
  apply unit_detection hz hl
  intro e w r hr hd
  apply independent e (embed K w) r hr
  simpa only [unitWord, Units.coe_prod, Units.val_pow_eq_pow_val, map_sub, map_mul,
    map_prod, map_pow, map_natCast, map_intCast] using map_dvd (embed K) hd

#print axioms circular_spec
#print axioms circular_embed
#print axioms unitRank
#print axioms representatives
#print axioms unit_detection
#print axioms unit_detection_of_embed

end
end Proofs.Beal.VariableUnits
