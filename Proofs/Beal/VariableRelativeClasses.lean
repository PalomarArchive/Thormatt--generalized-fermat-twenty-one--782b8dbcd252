module

public import Proofs.Beal.VariableTwoSubfields
import all Proofs.Beal.VariableTwoSubfields
import Proofs.Beal.ExceptionalUnramifiedCharacter
import Mathlib.Tactic

/-! # Two relative class numbers over the common real field

Put R = E⁺ and let B be fixed by inversion at q. On the q-primary
class group the j-negative part is controlled by the two ratios
h(R)/h(B⁺) and h(B)/h(B⁺). This permits arbitrary q-divisibility of h(B⁺).
The real class input at conductor p is recorded separately.
-/

@[expose] public section
namespace Proofs.Beal.VariableRelativeClasses

open NumberField VariableClassAction VariableRealFactor VariableAwayFields
open VariableTwoSubfields (B s degree_B cm_B minusNumerator)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500

variable {p q : ℕ}

section Tower
variable (C K E : Type*) [Field C] [NumberField C] [Field K] [NumberField K]
    [Field E] [NumberField E]

/-- Reduced numerator of h(K)/h(C). No divisibility assumption is needed. -/
def numerator : ℕ := classNumber K / Nat.gcd (classNumber K) (classNumber C)

theorem numerator_dvd : numerator C K ∣ classNumber K :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

variable [Algebra C K] [hq : Fact q.Prime]

/-- Extension of ideals has index prime to q if the relative degree and
the relative class numerator are both prime to q. -/
theorem index_coprime (degree : q.Coprime (Module.finrank C K))
    (relative : q.Coprime (numerator C K)) :
    q.Coprime (ClassGroup.extendedHom (𝓞 C) (𝓞 K)).range.index := by
  let f := ClassGroup.extendedHom (𝓞 C) (𝓞 K)
  have ker : q.Coprime (Nat.card f.ker) := by
    apply hq.out.coprime_iff_not_dvd.mpr
    intro hd
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' q hd
    have eq : x^q = 1 := hx ▸ pow_orderOf_eq_one x
    have one : x = 1 := Subtype.ext (VariableTransfer.trivial_of_extension degree
      (show (x.val)^q=1 from congrArg Subtype.val eq) x.property)
    rw [one,orderOf_one] at hx
    exact hq.out.ne_one hx.symm
  have nc : classNumber C = Nat.card f.ker * Nat.card f.range := by
    rw [Subgroup.card_ker_mul_card_range,Nat.card_eq_fintype_card]
    rfl
  have nk : classNumber K = Nat.card f.range * f.range.index := by
    rw [Subgroup.card_mul_index,Nat.card_eq_fintype_card]
    rfl
  apply Nat.Coprime.of_dvd_right _ (relative.mul_right ker)
  apply Nat.dvd_of_mul_dvd_mul_left
    (Nat.gcd_pos_of_pos_left (classNumber C) (classNumber_pos K))
  rw [numerator,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have eq : classNumber K * Nat.card f.ker = classNumber C * f.range.index := by
    rw [nk,nc]
    ac_rfl
  rw [eq]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) dvd_rfl

variable [Algebra K E]

omit hq in
private theorem fixed_twice (τ : E ≃+* E)
    (fix : ∀ a : C, τ (algebraMap K E (algebraMap C K a)) = algebraMap K E (algebraMap C K a))
    (z : ClassGroup (𝓞 C)) :
    action E τ (ClassGroup.extendedHom (𝓞 K) (𝓞 E) (ClassGroup.extendedHom (𝓞 C) (𝓞 K) z)) =
      ClassGroup.extendedHom (𝓞 K) (𝓞 E) (ClassGroup.extendedHom (𝓞 C) (𝓞 K) z) := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective z
  rw [ExceptionalUnramifiedCharacter.action_eq,ClassGroup.extendedHom_mk0,
    ClassGroup.extendedHom_mk0,ClassGroup.mulEquiv_mk0]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change (((I.val.map (algebraMap (𝓞 C) (𝓞 K))).map (algebraMap (𝓞 K) (𝓞 E))).map
    (RingOfIntegers.mapRingEquiv τ).toRingHom) = _
  have e : ((RingOfIntegers.mapRingEquiv τ).toRingHom.comp (algebraMap (𝓞 K) (𝓞 E))).comp
      (algebraMap (𝓞 C) (𝓞 K)) =
      (algebraMap (𝓞 K) (𝓞 E)).comp (algebraMap (𝓞 C) (𝓞 K)) := by
    apply RingHom.ext
    intro a
    apply RingOfIntegers.ext
    exact fix (a:C)
  rw [Ideal.map_map,Ideal.map_map,e,← Ideal.map_map]

/-- In a tower C → K → E, a class fixed over K, inverted by an
automorphism fixing C and killed by q must be trivial. -/
theorem trivial_fixed [IsGalois K E] (ho : Odd q)
    (lower : q.Coprime (Module.finrank C K)) (upper : q.Coprime (Module.finrank K E))
    (relative : q.Coprime (numerator C K)) (τ : E ≃+* E)
    (fix : ∀ a : C, τ (algebraMap K E (algebraMap C K a)) = algebraMap K E (algebraMap C K a))
    (x : ClassGroup (𝓞 E)) (killed : x^q = 1) (inverted : action E τ x = x⁻¹)
    (fixed : ∀ σ : E ≃ₐ[K] E, action E σ.toRingEquiv x = x) : x = 1 := by
  obtain ⟨y,hy⟩ := FortyOneNorm.fixed_power K E x fun σ => by
    rw [← ExceptionalUnramifiedCharacter.action_eq]
    exact fixed σ
  let f := ClassGroup.extendedHom (𝓞 C) (𝓞 K)
  obtain ⟨z,hz⟩ := f.range.pow_index_mem y
  have eq := fixed_twice C K E τ fix z
  change action E τ (ClassGroup.extendedHom (𝓞 K) (𝓞 E) (f z)) =
    ClassGroup.extendedHom (𝓞 K) (𝓞 E) (f z) at eq
  rw [hz,map_pow,hy,←pow_mul,map_pow,inverted,inv_pow] at eq
  have square : x ^ (Module.finrank K E * f.range.index * 2) = 1 := by
    rw [pow_mul,sq]
    exact mul_eq_one_iff_eq_inv.mpr eq.symm
  have cop := (upper.mul_right (index_coprime C K lower relative)).mul_right ho.coprime_two_right
  rw [← orderOf_eq_one_iff,← Nat.dvd_one,← cop]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one killed) (orderOf_dvd_of_pow_eq_one square)

end Tower

#print axioms index_coprime
#print axioms trivial_fixed

section Real

variable (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsCMField K] [IsCMField E]

private def inclusion : F K →+* F E :=
  ((algebraMap K E).comp (algebraMap (F K) K)).codRestrict (maximalRealSubfield E) (by
    intro x φ
    exact (mem_maximalRealSubfield_iff (x:K)).mp x.property (φ.comp (algebraMap K E)))

private theorem degree_real [Algebra (F K) (F E)] :
    Module.finrank (F K) (F E) = Module.finrank K E := by
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := ℚ) (M := F K))
  apply Nat.eq_of_mul_eq_mul_right (show (0:ℕ) < 2 by decide)
  calc
    _ = Module.finrank ℚ E := by
      rw [Module.finrank_mul_finrank,
        ← Algebra.IsQuadraticExtension.finrank_eq_two (F E) E,Module.finrank_mul_finrank]
    _ = _ := by
      rw [mul_right_comm,← Algebra.IsQuadraticExtension.finrank_eq_two (F K) K,
        Module.finrank_mul_finrank,Module.finrank_mul_finrank]

end Real

section Cyclotomic
variable [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type*) [Field E] [NumberField E] [IsCMField E] [IsCyclotomicExtension {p*q} ℚ E]

private theorem common_fixed (h : Range p q) (x : F (B E h)) :
    j E h (algebraMap (B E h) E (algebraMap (F (B E h)) (B E h) x)) =
      algebraMap (B E h) E (algebraMap (F (B E h)) (B E h) x) := by
  let _ := cm_B E h
  let y := inclusion (B E h) E x
  have eq : s E h (y:E) = (y:E) := by
    have mem : (y:E) ∈ B E h := (x:B E h).property
    rw [B,IntermediateField.mem_fixedField_iff] at mem
    exact mem (s E h) (Subgroup.mem_zpowers _)
  change IsCMField.complexConj E (j E h (y:E)) = (y:E) at eq
  have both := congrArg (IsCMField.complexConj E) eq
  rw [IsCMField.complexConj_apply_apply,IsCMField.complexConj_apply_eq_self] at both
  exact both

private theorem commute (h : Range p q) (x : ClassGroup (𝓞 E)) :
    action E (j E h) (action E (IsCMField.complexConj E).toRingEquiv x) =
    action E (IsCMField.complexConj E).toRingEquiv (action E (j E h) x) := by
  have comm : sigma E h * (IsCMField.complexConj E).restrictScalars ℚ =
      (IsCMField.complexConj E).restrictScalars ℚ * sigma E h := by
    apply (IsCyclotomicExtension.Rat.galEquivZMod (p*q) E).injective
    rw [map_mul,map_mul]
    exact mul_comm _ _
  have e : j E h * (IsCMField.complexConj E).toRingEquiv =
      (IsCMField.complexConj E).toRingEquiv * j E h := by
    exact congrArg AlgEquiv.toRingEquiv comm
  change descend E _ (descend E _ x) = descend E _ (descend E _ x)
  rw [←descend_mul,←descend_mul,e]

/-- Only the j-negative real component has to be excluded to make complex
conjugation act by inversion on j-inverted classes. -/
theorem conj_inverts (h : Range p q) (ho : Odd q)
    (real : q.Coprime (numerator (F (B E h)) (F E)))
    (x : ClassGroup (𝓞 E)) (killed : x^q=1) (inverted : action E (j E h) x = x⁻¹) :
    action E (IsCMField.complexConj E).toRingEquiv x = x⁻¹ := by
  let _ := cm_B E h
  let _ : Algebra (F (B E h)) (F E) := (inclusion (B E h) E).toAlgebra
  let c := IsCMField.complexConj E
  let t := action E c.toRingEquiv
  have tt : t (t x) = x := by
    have e : c.toRingEquiv * c.toRingEquiv = 1 := by
      ext y
      exact IsCMField.complexConj_apply_apply E y
    exact (descend_mul E c.toRingEquiv c.toRingEquiv x).symm.trans
      (by rw [e,descend_one])
  have fixed : t (t x*x) = t x*x := by rw [map_mul,tt,mul_comm]
  apply mul_eq_one_iff_eq_inv.mp
  apply trivial_fixed (F (B E h)) (F E) E ho
    (by rw [degree_real,degree_B E h ho]; exact ho.coprime_two_right)
    (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; exact ho.coprime_two_right)
    real (j E h) (common_fixed E h)
  · rw [mul_pow,← map_pow,killed,map_one,one_mul]
  · rw [map_mul,commute,inverted,map_inv,mul_inv]
  · intro σ
    have mem : σ ∈ Subgroup.zpowers c := by
      rw [IsCMField.zpowers_complexConj_eq_top]
      trivial
    obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr mem
    exact VariableTwoSubfields.fixed_power (F E) E c (t x*x) fixed n

/-- The exact relative conditions imply the class input for the joint
character argument, with no restriction on the residue order or p−1. -/
theorem no_inverted (h : Range p q) (ho : Odd q)
    (real : q.Coprime (numerator (F (B E h)) (F E)))
    (minus : q.Coprime (minusNumerator (B E h))) :
    VariableDetection.NoInvertedClasses q (j E h) := by
  let _ := IsCyclotomicExtension.isAbelianGalois {p*q} ℚ E
  let _ := cm_B E h
  intro I killed inverted
  let x := ClassGroup.mk E I
  have neg : action E (j E h) x = x⁻¹ := action_inverted E _ I inverted
  have fixed : action E (s E h).toRingEquiv x = x := by
    change descend E ((IsCMField.complexConj E).toRingEquiv * j E h) x = x
    rw [descend_mul]
    change action E (IsCMField.complexConj E).toRingEquiv (action E (j E h) x) = x
    rw [neg,map_inv,conj_inverts E h ho real x killed neg,inv_inv]
  apply trivial_fixed (F (B E h)) (B E h) E ho
    (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; exact ho.coprime_two_right)
    (by rw [degree_B E h ho]; exact ho.coprime_two_right)
    minus (j E h) (common_fixed E h) x killed neg
  intro σ
  let H := Subgroup.zpowers (s E h)
  let g := (IntermediateField.subgroupEquivAlgEquiv H).symm σ
  have hg : (g:E ≃ₐ[ℚ] E).toRingEquiv = σ.toRingEquiv := by
    apply RingEquiv.ext
    intro y
    exact congrFun (IntermediateField.coe_subgroupEquivAlgEquiv_symm_apply H σ) y
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr g.property
  rw [← hg,← hn]
  exact VariableTwoSubfields.fixed_power ℚ E (s E h) x fixed n

/-- The earlier test on the entire real class number implies the new test. -/
theorem real_of_full (h : Range p q) (real : q.Coprime (classNumber (F E))) :
    q.Coprime (numerator (F (B E h)) (F E)) :=
  Nat.Coprime.of_dvd_right (numerator_dvd _ _) real

end Cyclotomic

/-- A separate class-number condition at the real conductor-p field. -/
theorem norm_classes (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (real : q.Coprime (classNumber (F K))) : NormClasses q K :=
  NormClasses.of_real real

#print axioms conj_inverts
#print axioms no_inverted
#print axioms real_of_full
#print axioms norm_classes

end
end Proofs.Beal.VariableRelativeClasses
