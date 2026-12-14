module

public import Proofs.Beal.VariableAwayFields
public import Proofs.Beal.VariableClassAction
public import Proofs.Beal.FortyOneNorm
import Proofs.Beal.ExceptionalUnramifiedCharacter
import all Proofs.Beal.VariableAwayFields
import Mathlib.Tactic

/-! # Two subfields suffice for the inverted class test

Suppose c is complex conjugation and j acts by inversion on an ideal
class killed by q. Coprimality of q with the real class number forces
c to act by inversion too. The class is therefore fixed by c j and
descends under the second quadratic norm up to a square.
-/

@[expose] public section
namespace Proofs.Beal.VariableTwoSubfields

open NumberField VariableClassAction VariableRealFactor VariableAwayFields
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

variable {p q : ℕ}

section General
variable (C E : Type*) [Field C] [NumberField C] [Field E] [NumberField E]

/-- The norm of a fixed class extends back to its degree-th power. -/
theorem trivial_fixed [Algebra C E] [IsGalois C E]
    (degree : q.Coprime (Module.finrank C E)) (classes : q.Coprime (classNumber C))
    (x : ClassGroup (𝓞 E)) (hx : x^q = 1)
    (fixed : ∀ σ : E ≃ₐ[C] E, action E σ.toRingEquiv x = x) : x = 1 := by
  obtain ⟨y,hy⟩ := FortyOneNorm.fixed_power C E x fun σ => by
    rw [← ExceptionalUnramifiedCharacter.action_eq]
    exact fixed σ
  have h : x^(Module.finrank C E * classNumber C) = 1 := by
    rw [pow_mul,← hy,← map_pow,classNumber,pow_card_eq_one,map_one]
  rw [← orderOf_eq_one_iff,← Nat.dvd_one,← degree.mul_right classes]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx) (orderOf_dvd_of_pow_eq_one h)

omit [NumberField C] in
private theorem fixed_power [Algebra C E] (σ : E ≃ₐ[C] E) (x : ClassGroup (𝓞 E))
    (fixed : action E σ.toRingEquiv x = x) (n : ℕ) :
    action E (σ^n).toRingEquiv x = x := by
  induction n with
  | zero => rw [pow_zero]; exact descend_one E x
  | succ n ih =>
    rw [pow_succ]
    exact (descend_mul E (σ^n).toRingEquiv σ.toRingEquiv x).trans
      ((congrArg (action E (σ^n).toRingEquiv) fixed).trans ih)

variable [IsCMField E]

/-- Complex conjugation acts by inversion on every q-torsion class. -/
theorem conj_inverts (ho : Odd q) (real : q.Coprime (classNumber (F E)))
    (x : ClassGroup (𝓞 E)) (hx : x^q = 1) :
    action E (IsCMField.complexConj E).toRingEquiv x = x⁻¹ := by
  let c := IsCMField.complexConj E
  let t := action E c.toRingEquiv
  have tt : t (t x) = x := by
    have h : c.toRingEquiv * c.toRingEquiv = 1 := by
      ext y
      exact IsCMField.complexConj_apply_apply E y
    exact (descend_mul E c.toRingEquiv c.toRingEquiv x).symm.trans
      (by rw [h,descend_one])
  have fixed : t (t x*x) = t x*x := by rw [map_mul,tt,mul_comm]
  apply mul_eq_one_iff_eq_inv.mp
  apply trivial_fixed (F E) E (q := q) (by
    rw [Algebra.IsQuadraticExtension.finrank_eq_two]
    exact ho.coprime_two_right) real
  · rw [mul_pow,← map_pow,hx,map_one,mul_one]
  · intro σ
    have mem : σ ∈ Subgroup.zpowers c := by
      rw [IsCMField.zpowers_complexConj_eq_top]
      trivial
    obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr mem
    exact fixed_power (F E) E c (t x*x) fixed n

/-- The real subfields of a CM tower have the same relative degree. -/
theorem real_class_coprime [Fact q.Prime] [IsCMField C] [Algebra C E]
    (cop : q.Coprime (Module.finrank C E)) (test : q.Coprime (classNumber (F E))) :
    q.Coprime (classNumber (F C)) := by
  let f := (algebraMap C E).comp (algebraMap (F C) C)
  let g : F C →+* F E := f.codRestrict (maximalRealSubfield E) (by
    intro x φ
    exact (mem_maximalRealSubfield_iff (x:C)).mp x.property (φ.comp (algebraMap C E)))
  let _ : Algebra (F C) (F E) := g.toAlgebra
  apply VariableTransfer.classNumber_coprime (E := F E) _ test
  have deg : Module.finrank (F C) (F E) = Module.finrank C E := by
    apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := ℚ) (M := F C))
    apply Nat.eq_of_mul_eq_mul_right (show (0:ℕ) < 2 by decide)
    calc
      _ = Module.finrank ℚ E := by
        rw [Module.finrank_mul_finrank,
          ← Algebra.IsQuadraticExtension.finrank_eq_two (F E) E,Module.finrank_mul_finrank]
      _ = _ := by
        rw [mul_right_comm,← Algebra.IsQuadraticExtension.finrank_eq_two (F C) C,
          Module.finrank_mul_finrank,Module.finrank_mul_finrank]
  rwa [deg]

end General

#print axioms trivial_fixed
#print axioms conj_inverts
#print axioms real_class_coprime

/-- Numerator of h(C)/h(C⁺) in lowest terms. Working with the reduced
numerator avoids any assumption that this quotient is integral. -/
def minusNumerator (C : Type*) [Field C] [NumberField C] : ℕ :=
  classNumber C / Nat.gcd (classNumber C) (classNumber (F C))

theorem full_of_parts (C : Type*) [Field C] [NumberField C]
    (real : q.Coprime (classNumber (F C))) (minus : q.Coprime (minusNumerator C)) :
    q.Coprime (classNumber C) := by
  have common := Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right (classNumber C) _) real
  have all := minus.mul_right common
  rwa [minusNumerator,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at all

section Cyclotomic
variable [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type*) [Field E] [NumberField E] [IsCMField E] [IsCyclotomicExtension {p*q} ℚ E]

/-- Fix the p-th roots and invert the q-th roots. -/
def s (h : Range p q) : E ≃ₐ[ℚ] E :=
  (IsCMField.complexConj E).restrictScalars ℚ * sigma E h

theorem s_p (h : Range p q) {w : E} (hw : w^p = 1) : s E h w = w := by
  change IsCMField.complexConj E (j E h w) = _
  rw [j_z E h hw,map_inv₀,complex_root E hp.out.pos hw,inv_inv]

theorem s_q (h : Range p q) {w : E} (hw : w^q = 1) : s E h w = w⁻¹ := by
  change IsCMField.complexConj E (j E h w) = _
  rw [j_xi E h hw,complex_root E hq.out.pos hw]

/-- The q-inversion subfield B. -/
abbrev B (h : Range p q) := IntermediateField.fixedField (Subgroup.zpowers (s E h))

theorem degree_B (h : Range p q) (ho : Odd q) : Module.finrank (B E h) E = 2 := by
  rw [B,IntermediateField.finrank_fixedField_eq_card,Nat.card_zpowers]
  apply orderOf_eq_prime_iff.mpr
  constructor
  · let c := (IsCMField.complexConj E).restrictScalars ℚ
    have comm : Commute c (sigma E h) := by
      apply (IsCyclotomicExtension.Rat.galEquivZMod (p*q) E).injective
      rw [map_mul,map_mul]
      exact mul_comm _ _
    have c2 : c^2 = 1 := by
      rw [sq]
      ext x
      exact IsCMField.complexConj_apply_apply E x
    change (c*sigma E h)^2 = _
    rw [comm.mul_pow,c2,one_mul,← order_sigma E h,pow_orderOf_eq_one]
  · intro eq
    have hw := xi_primitive E h
    have he := s_q E h hw.pow_eq_one
    rw [eq,AlgEquiv.one_apply] at he
    have hd : q ∣ 2 := by
      apply (hw.pow_eq_one_iff_dvd 2).mp
      rw [sq]
      exact (congrArg (· * xi E h) he).trans (inv_mul_cancel₀ (hw.ne_zero hq.out.ne_zero))
    exact hq.out.ne_one (Nat.eq_one_of_dvd_coprimes ho.coprime_two_right (dvd_refl q) hd)

theorem cm_B (h : Range p q) : IsCMField (B E h) := by
  let _ := IsCyclotomicExtension.isAbelianGalois {p*q} ℚ E
  have hz : z E h ∈ B E h := by
    rw [B,IntermediateField.mem_fixedField_iff,Subgroup.forall_mem_zpowers]
    apply (MulAction.mem_fixedBy_zpowers_iff_mem_fixedBy (g := s E h) (a := z E h)).mpr
    exact s_p E h (z_primitive E h).pow_eq_one
  let u : B E h := ⟨z E h,hz⟩
  have hu : IsPrimitiveRoot u p := IsPrimitiveRoot.of_map_of_injective
    (f := algebraMap (B E h) E) (z_primitive E h) (algebraMap (B E h) E).injective
  let _ : IsTotallyComplex (B E h) := by
    let t := IntermediateField.adjoin ℚ ({u} : Set (B E h))
    let _ : IsCyclotomicExtension {p} ℚ t := hu.intermediateField_adjoin_isCyclotomicExtension ℚ
    let _ : IsTotallyComplex t := IsCyclotomicExtension.Rat.isTotallyComplex t h.odd
    exact isTotallyComplex_of_algebra t (B E h)
  exact IsCMField.of_isAbelianGalois (B E h)

theorem no_inverted (h : Range p q) (ho : Odd q)
    (real : q.Coprime (classNumber (F E))) (other : q.Coprime (classNumber (B E h))) :
    VariableDetection.NoInvertedClasses q (j E h) := by
  let _ := IsCyclotomicExtension.isAbelianGalois {p*q} ℚ E
  intro I killed inverted
  let x := ClassGroup.mk E I
  have fixed : action E (s E h).toRingEquiv x = x := by
    change descend E ((IsCMField.complexConj E).toRingEquiv * j E h) x = x
    rw [descend_mul]
    change action E (IsCMField.complexConj E).toRingEquiv (action E (j E h) x) = x
    rw [show action E (j E h) x = x⁻¹ from action_inverted E _ I inverted,
      map_inv,conj_inverts E ho real x killed,inv_inv]
  apply trivial_fixed (B E h) E (q := q) (by rw [degree_B E h ho]; exact ho.coprime_two_right)
    other x killed
  intro σ
  let H := Subgroup.zpowers (s E h)
  let g := (IntermediateField.subgroupEquivAlgEquiv H).symm σ
  have hg : (g:E ≃ₐ[ℚ] E).toRingEquiv = σ.toRingEquiv := by
    apply RingEquiv.ext
    intro y
    exact congrFun (IntermediateField.coe_subgroupEquivAlgEquiv_symm_apply H σ) y
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr g.property
  rw [← hg,← hn]
  exact fixed_power ℚ E (s E h) x fixed n

/-- Once the real class number of E passes, the only further class input
is the relative class numerator of the q-inversion fixed field. -/
theorem no_inverted_of_minus (h : Range p q) (ho : Odd q)
    (real : q.Coprime (classNumber (F E))) (minus : q.Coprime (minusNumerator (B E h))) :
    VariableDetection.NoInvertedClasses q (j E h) := by
  let _ := cm_B E h
  apply no_inverted E h ho real
  apply full_of_parts _ _ minus
  apply real_class_coprime (B E h) E _ real
  rw [degree_B E h ho]
  exact ho.coprime_two_right

/-- The class-number input on the real field of conductor p follows from
the one on the full real field, as the intervening degree is q−1. -/
theorem norm_classes (h : Range p q) (real : q.Coprime (classNumber (F E)))
    (C : Type*) [Field C] [NumberField C] [IsCMField C] [IsCyclotomicExtension {p} ℚ C] :
    NormClasses q C := by
  let f := embed E (IsCyclotomicExtension.zeta_spec p ℚ C) (z_primitive E h)
  let _ : Algebra C E := f.toAlgebra
  exact NormClasses.of_real (real_class_coprime C E (VariableTransfer.degree_coprime h.ne.symm) real)

#print axioms degree_B
#print axioms cm_B
#print axioms no_inverted
#print axioms no_inverted_of_minus
#print axioms norm_classes

end Cyclotomic

end
end Proofs.Beal.VariableTwoSubfields
