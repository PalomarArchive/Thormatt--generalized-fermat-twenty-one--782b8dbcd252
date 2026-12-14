module

public import Proofs.Beal.VariableConductorKlein
import all Proofs.Beal.VariableAwayFields
import Mathlib.RingTheory.Frobenius
import Mathlib.Tactic

/-! # Norm restrictions in the two degree-ten fixed fields

Lift arithmetic Frobenius to the whole cyclotomic field. Away from the
conductor it raises both roots of unity to the norm power. Its restriction
to the intermediate base is either the identity or the defining involution.
This gives a square condition on the exponent at 23, also above 2.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorFrobenius
open NumberField VariableAwayFields VariableConductorGenerator
open VariableConductorFields VariableConductorKlein VariableConductorSubfields
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6200

private theorem lift_frobenius (F L : Type*) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois ℚ L]
    (P : Ideal (𝓞 F)) [hp : P.IsMaximal] (hne : P ≠ ⊥) :
    ∃ σ : Gal(L/ℚ), (∀ x : F, σ (algebraMap F L x) = algebraMap F L x) ∧
    ∀ (m : ℕ), Nat.Prime m → ¬m ∣ P.absNorm →
      ∀ (x : L), IsPrimitiveRoot x m → σ x = x ^ P.absNorm := by
  let _ : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun x => by
    simp only [eq_ratCast,map_ratCast]
  let _ : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  let G := Gal(L/F)
  have : IsGaloisGroup G (𝓞 F) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing G (𝓞 F) (𝓞 L) F L
  obtain ⟨Q,hQ,hOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 L) P
  have : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q (Ideal.ne_bot_of_liesOver_of_ne_bot hne Q)
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) G Q
  refine ⟨σ.restrictScalars ℚ, σ.commutes, ?_⟩
  intro m hm hgood x hx
  have hu : P = Q.under (𝓞 F) := hOver.over
  have avoid : (m : 𝓞 L) ∉ Q := by
    intro mem
    have small : (m : 𝓞 F) ∈ P := by
      rw [hu,Ideal.under_def,Ideal.mem_comap,map_natCast]
      exact mem
    have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr small)
    rw [Ideal.absNorm_span_natCast] at hd
    have one := Nat.eq_one_of_dvd_coprimes ((hm.coprime_iff_not_dvd.mpr hgood).pow_left _)
      hd (dvd_refl _)
    exact hp.ne_top (Ideal.absNorm_eq_one_iff.mp one)
  let a : 𝓞 L := ⟨x,hx.isIntegral hm.pos⟩
  have ha : a ^ m = 1 := by
    apply Subtype.ext
    exact hx.pow_eq_one
  have eq := AlgHom.IsArithFrobAt.apply_of_pow_eq_one hσ ha avoid
  rw [←hu] at eq
  have eq' := congrArg (algebraMap (𝓞 L) L) eq
  rw [map_pow] at eq'
  rw [Ideal.absNorm_apply]
  exact eq'

private theorem two_restrictions (B L : Type*) [Field B] [NumberField B] [Field L]
    [NumberField L] [Algebra B L] [Normal ℚ B] (δ : Gal(B/ℚ)) (hδ : δ^2 = 1)
    (γ : Gal(L/ℚ))
    (fix : ∀ x : B, x ∈ Fixed δ → γ (algebraMap B L x) = algebraMap B L x) :
    (∀ x : B, γ (algebraMap B L x) = algebraMap B L x) ∨
    (∀ x : B, γ (algebraMap B L x) = algebraMap B L (δ x)) := by
  let ρ := γ.restrictNormal B
  have mem : ρ ∈ Subgroup.zpowers δ := by
    rw [←IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers δ), IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply (algebraMap B L).injective
    exact (γ.restrictNormal_commutes B x).trans (fix x hx)
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr mem
  have eq : ρ = δ ^ (n%2) := hn.symm.trans (pow_eq_pow_of_modEq (Nat.mod_modEq n 2).symm hδ)
  have compat (x : B) : γ (algebraMap B L x) = algebraMap B L (ρ x) :=
    (γ.restrictNormal_commutes B x).symm
  rcases (show n%2=0 ∨ n%2=1 by omega) with h|h
  · rw [h,pow_zero] at eq
    exact .inl fun x => by rw [compat,eq,AlgEquiv.one_apply]
  · rw [h,pow_one] at eq
    exact .inr fun x => by rw [compat,eq]

private theorem power_mod {L : Type*} [Field L] {x : L} {p m n : ℕ}
    (hx : IsPrimitiveRoot x p) (hp : 0 < p) (e : x^m = x^n) :
    m % p = n % p := by
  apply hx.pow_inj (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
  rw [pow_eq_pow_of_modEq (Nat.mod_modEq m p) hx.pow_eq_one,
    pow_eq_pow_of_modEq (Nat.mod_modEq n p) hx.pow_eq_one,e]

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {23*11} ℚ E]
    (h : Range 23 11) (odd : Odd 11) (e : Bool)

private theorem signs_of_base (σ : Gal(E/ℚ))
    (hf : ∀ x : K E h, σ (algebraMap (K E h) E x) = algebraMap (K E h) E x) :
    σ (xi E h) = xi E h ∧ ∃ t : ℕ, σ (z E h) = z E h ^ (t^2) := by
  have mem : σ ∈ Subgroup.zpowers (sigma4 E h) := by
    rw [←IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers (sigma4 E h)),
      IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx => hf ⟨x,hx⟩
  obtain ⟨i,hi⟩ := mem_powers_iff_mem_zpowers.mpr mem
  change sigma4 E h ^ i = σ at hi
  refine ⟨hf (smallRoot E h), 2^i, ?_⟩
  rw [←hi,pow_right_comm,show 2^2=4 by decide]
  clear hi
  induction i with
  | zero => rw [pow_zero,AlgEquiv.one_apply,pow_zero,pow_one]
  | succ i ih =>
      rw [pow_succ,AlgEquiv.mul_apply,sigma4_z,map_pow,ih,pow_succ (4:ℕ),pow_mul]

private theorem extend_signs :
    ∃ ρ : Gal(E/ℚ),
    (∀ x : K E h, ρ (algebraMap (K E h) E x) = algebraMap (K E h) E
      ((if e then C E h odd else J E h * C E h odd) x)) ∧
    ρ (xi E h) = (xi E h)⁻¹ ∧
    ρ (z E h) = (z E h) ^ (if e then 22 else 1 : ℕ) := by
  let _ := cm_K E h odd
  let _ : IsCMField E := IsCyclotomicExtension.Rat.isCMField E
    (S:={23*11}) ⟨_,Set.mem_singleton _,by decide⟩
  let c := (IsCMField.complexConj E).restrictScalars ℚ
  have rest (x : K E h) :
      c (algebraMap (K E h) E x) = algebraMap (K E h) E (C E h odd x) := by
    let φ : E →+* ℂ := Classical.choice (inferInstance : Nonempty _)
    apply φ.injective
    change φ (IsCMField.complexConj E _) =
      (φ.comp (algebraMap (K E h) E)) (IsCMField.complexConj (K E h) x)
    rw [IsCMField.complexEmbedding_complexConj,IsCMField.complexEmbedding_complexConj]
    rfl
  have hξ := (xi_primitive E h).pow_eq_one
  have hz := (z_primitive E h).pow_eq_one
  have cξ : c (xi E h) = (xi E h)⁻¹ := complex_root E (by decide : 0<11) hξ
  have cz : c (z E h) = (z E h)⁻¹ := complex_root E (by decide : 0<23) hz
  cases e with
  | true =>
    refine ⟨c,rest,cξ,?_⟩
    change c (z E h) = (z E h)^22
    rw [cz]
    exact inv_eq_of_mul_eq_one_right ((pow_succ' _ 22).symm.trans hz)
  | false =>
    refine ⟨sigma E h * c,?_,?_,?_⟩
    · intro x
      rw [AlgEquiv.mul_apply,rest]
      rfl
    · rw [AlgEquiv.mul_apply,cξ,map_inv₀]
      exact congrArg Inv.inv (j_xi E h hξ)
    · change (sigma E h * c) (z E h) = (z E h)^1
      rw [AlgEquiv.mul_apply,cz,map_inv₀,pow_one]
      change (j E h (z E h))⁻¹ = _
      rw [j_z E h hz,inv_inv]

private theorem congruences (n : ℕ) (σ : Gal(E/ℚ))
    (hξ : σ (xi E h) = (xi E h)^n)
    (hz : σ (z E h) = (z E h)^n)
    (fix : ∀ x : K E h, x ∈ Fixed (if e then C E h odd else J E h * C E h odd) →
        σ (algebraMap (K E h) E x) = algebraMap (K E h) E x) :
    (n%11=1 ∨ n%11=10) ∧
      ∃ t : ℕ, t^2%23=((if e && n%11==10 then 22 else 1)*n)%23 := by
  let _ := IsCyclotomicExtension.isAbelianGalois {23*11} ℚ E
  let δ := if e then C E h odd else J E h * C E h odd
  have hs : δ^2=1 := by
    dsimp only [δ]
    split
    · exact C_sq E h odd
    · rw [(commute E h odd).mul_pow,J_sq,C_sq,one_mul]
  rcases two_restrictions (K E h) E δ hs σ fix with he|he
  · obtain ⟨a,t,b⟩ := signs_of_base E h σ he
    have r : n%11=1 := power_mod (xi_primitive E h) (by decide)
      (hξ.symm.trans (a.trans (pow_one _).symm))
    refine ⟨.inl r,t,?_⟩
    simp only [r,show ((1:ℕ)==10) = false by decide,Bool.and_false, Bool.false_eq_true,
      ite_false,one_mul]
    exact power_mod (z_primitive E h) (by decide) (b.symm.trans hz)
  · obtain ⟨ρ,hr,hξ',hz'⟩ := extend_signs E h odd e
    have fixed (x : K E h) : (σ * ρ) (algebraMap (K E h) E x) = algebraMap (K E h) E x := by
      rw [AlgEquiv.mul_apply,hr,he]
      exact congrArg (algebraMap (K E h) E)
        (DFunLike.congr_fun ((sq δ).symm.trans hs) x)
    obtain ⟨a,t,b⟩ := signs_of_base E h (σ*ρ) fixed
    rw [AlgEquiv.mul_apply,hξ',map_inv₀,hξ] at a
    have ax : xi E h ^ n = xi E h ^ 10 := (inv_eq_iff_eq_inv.mp a).trans
      (inv_eq_of_mul_eq_one_right ((pow_succ' _ 10).symm.trans (xi_primitive E h).pow_eq_one))
    have r : n%11=10 := power_mod (xi_primitive E h) (by decide) ax
    refine ⟨.inr r,t,?_⟩
    rw [AlgEquiv.mul_apply,hz',map_pow,hz,←pow_mul,mul_comm n] at b
    simp only [r,beq_self_eq_true,Bool.and_true]
    exact power_mod (z_primitive E h) (by decide) b.symm

/-- The two norm restrictions, including primes above 2. The Boolean
selects the fixed field of C when true and of JC when false. -/
theorem necessary
    (P : Ideal (𝓞 (Fixed (if e then C E h odd else J E h * C E h odd))))
    [P.IsMaximal] (n : ℕ) (hn : n = P.absNorm) (h₁₁ : ¬11 ∣ n) (h₂₃ : ¬23 ∣ n) :
    (n%11=1 ∨ n%11=10) ∧
      ∃ t : ℕ, t^2%23=((if e && n%11==10 then 22 else 1)*n)%23 := by
  subst n
  let F := ↥(Fixed (if e then C E h odd else J E h * C E h odd))
  let _ : Algebra F E := ((algebraMap (K E h) E).comp (algebraMap F (K E h))).toAlgebra
  let _ : IsGalois ℚ E := IsCyclotomicExtension.isGalois {23*11} ℚ E
  have ne : P ≠ ⊥ := by
    intro eq
    apply h₁₁
    rw [eq,Ideal.absNorm_bot]
    exact dvd_zero _
  obtain ⟨σ,hfix,hσ⟩ := lift_frobenius F E P ne
  refine congruences E h odd e _ σ
    (hσ 11 (by decide) h₁₁ _ (xi_primitive E h))
    (hσ 23 (by decide) h₂₃ _ (z_primitive E h)) ?_
  intro x hx
  exact hfix (⟨x,hx⟩ : F)

#print axioms necessary

end
end Proofs.Beal.VariableConductorFrobenius
