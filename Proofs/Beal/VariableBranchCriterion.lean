module

public import Proofs.Beal.VariableJointCriterion
public import Proofs.Beal.VariableSlopeSieve
import Mathlib.Tactic

/-! # Branchwise sieve for generalized Fermat equations with equal left exponents

The usual ramified scalar tests can be replaced individually by
obstructions to q-th powers in the real cyclotomic field. The unramified
equal-slope condition and the conductor coprimality remain explicit.
-/

@[expose] public section
namespace Proofs.Beal.VariableBranchCriterion

open NumberField VariableWitt VariableCusp VariableDetection VariableRealFactor
open VariableMultiples VariableJointUnits VariableRealUnit VariableQuotient
open VariableSubstitution VariableSlopeSieve
open VariableJointCriterion (Inverts)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [NumberField K] [IsCMField K] {z : K} (hz : IsPrimitiveRoot z p)

omit hp in
theorem scale_of_coprime (cop : q.Coprime (p-1)) :
    scale p q < q ∧ ∃ m : ℕ, (p-1)*scale p q = 1+q*m := by
  have h : ((p-1 : ℕ) : ZMod q) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact hq.out.coprime_iff_not_dvd.mp cop
  have he : ((1 : ℕ) : ZMod q) = (((p-1)*scale p q : ℕ) : ZMod q) := by
    rw [Nat.cast_one,Nat.cast_mul,scale,ZMod.natCast_zmod_val,mul_inv_cancel₀ h]
  have hp : 1 ≤ (p-1)*scale p q := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,Nat.cast_zero,Nat.cast_one] at he
    exact one_ne_zero he
  obtain ⟨m,hm⟩ := (Nat.modEq_iff_dvd' hp).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)
  exact ⟨ZMod.val_lt _,m,by omega⟩

omit [IsCMField K] in
/-- Every prior scalar certificate discharges the new branch tests. -/
theorem of_scalar (hl : 2 < q) (ht : VariableSlope.ScalarTests p q) : Tests hz q where
  coprime := conductor_coprime hl ht
  diagonal := by simpa [VariableScalarLift.EqualException] using ht.diagonal
  axis := fun hx => (ht.axis hx).elim
  ramified := fun hx => (ht.ramified (by simpa [VariableScalarLift.EqualException] using hx)).elim

section Roots
variable [IsCyclotomicExtension {p} ℚ K]
include hz

theorem alternatives (h : q < p) (hl : 2 < q) (sieve : Tests hz q)
    (minus : NoInvertedClasses q K) (classes : NormClasses q K) (detect : UnitDetection q K)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p = c^q) (hc : c ≠ 0) :
    VariableSum.Alternatives p q a b := by
  have hpo := hp.out.odd_of_ne_two (hl.trans h).ne'
  have hqo := hq.out.odd_of_ne_two hl.ne'
  obtain ⟨hab,e,u,_,cases,hs,ram,_,_,hu,_⟩ := VariableSum.integer_factors hpo hqo hg he hc
  have cop := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  have hy := quotient_power hpo hqo cop hz minus hg he hc
  have hf := VariableFrobenius.crossDifference_zero hz h hl hab hy
  have split := VariableScalarLift.integer_branches hl (hq.out.coprime_iff_not_dvd.mp cop)
    hab cases he hs hf
  refine ⟨hab,e,u,cases,hs,ram,hu,?_⟩
  rcases split with ⟨rfl,ha,bad⟩ | ⟨ha,bad⟩ | good
  · rw [mul_one] at hs
    exact (rule_out_axis hz (sieve.axis bad) hpo cop classes detect hab he (ram.mp rfl) hs ha).elim
  · rcases cases with rfl|rfl
    · exact (sieve.diagonal bad).elim
    rw [mul_one] at hs
    exact (rule_out_equal hz (sieve.ramified bad) hpo cop classes detect hab he (ram.mp rfl) hs ha).elim
  exact good

theorem real_branches (h : q < p) (hl : 2 < q) (sieve : Tests hz q)
    (minus : NoInvertedClasses q K) (classes : NormClasses q K) (detect : UnitDetection q K)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p = c^q) (hc : c ≠ 0) :
    RealBranches hz q a b := by
  obtain ⟨hab,e,u,cases,hs,ram,hu,branches⟩ :=
    alternatives hz h hl sieve minus classes detect hg he hc
  have hpo := hp.out.odd_of_ne_two (hl.trans h).ne'
  have cop := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  have hQ := quadratic_ne_zero hz hpo he hc
  have q0 := hq.out.ne_zero
  refine ⟨hab,u,?_⟩
  rcases branches with ⟨rfl,ha,hq'⟩ | ⟨hd,hq',hn⟩
  · have hp' : ¬ (p : ℤ) ∣ a+b := fun h => Nat.zero_ne_one (ram.mpr h)
    obtain ⟨y,hy⟩ := axis_root hz hpo classes detect hab he hp' ha
    simp only [mul_zero,pow_zero,one_mul] at hs
    exact ⟨y,hu,fun h => hQ (by rw [hy,h,zero_pow q0]),.inl ⟨hp',ha,hq',hs,hy⟩⟩
  rcases cases with rfl | rfl
  · have hp' : ¬ (p : ℤ) ∣ a+b := fun h => Nat.zero_ne_one (ram.mpr h)
    obtain ⟨m,hm⟩ := (scale_of_coprime sieve.coprime).2
    obtain ⟨y,hy⟩ := unramified_root hz hpo cop classes detect hm hab he hp' hd hn
    have hne := mul_ne_zero (pow_ne_zero (2*scale p q)
      (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : O K) ≠ 0)) hQ
    simp only [mul_zero,pow_zero,one_mul] at hs
    exact ⟨y,hu,fun h => hne (by rw [hy,h,zero_pow q0,mul_zero]),
      .inr (.inl ⟨hp',hd,hq',hn,hs,hy⟩)⟩
  · have hp' := ram.mp rfl
    obtain ⟨y,hy⟩ := ramified_root hz hpo cop classes detect hab he hp' hd hn
    rw [mul_one] at hs
    exact ⟨y,hu,fun h => hQ (by rw [hy,h,zero_pow q0,mul_zero]),
      .inr (.inr ⟨hp',hd,hq',hn,hs,hy⟩)⟩

end Roots

variable [ho : Fact (Odd q)]

structure Certificate (p q : ℕ) [Fact p.Prime] [Fact q.Prime] where
  lt : q < p
  real : VariableMatrix.Certificate p q
  layers : ∀ m : ℕ, Odd m → m+2 ≤ q → Nonempty (VariableLocalRank.Layer p q m)
  data : Branch → VariableResidue.Cert
  lift : ∀ br, (data br).liftCheck p q br
  residue : ∀ br, (data br).residueCheck p q br

def of_joint (C : VariableJointCriterion.Certificate p q) : Certificate p q :=
  ⟨C.lt,C.real,C.layers,C.data,C.lift,C.residue⟩

namespace Certificate
variable (C : Certificate p q) (inv : Inverts p q)
include C inv

theorem excluded_of_minus (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsCyclotomicExtension {p*q} ℚ E] {B : Type*} [Field B] [NumberField B] [IsCMField B]
    [IsCyclotomicExtension {p} ℚ B]
    (sieve : Tests (IsCyclotomicExtension.zeta_spec p ℚ B) q)
    (minus : NoInvertedClasses q (VariableFields.j E C.lt)) (norm : NormClasses q B) :
    Excluded p q := by
  obtain ⟨n,hn,hd⟩ := inv
  obtain ⟨w,hw,_⟩ := residue_root q hn hd
  let L := GaloisField q (2*n)
  let j := iterateFrobenius L q n
  have neg (a : Roots p L) : j a.val = a.val⁻¹ := frobenius_inverts q a.property hd
  have tests (a : Roots p L) : VariableModels.Tests C.lt a.property (neg a) ho.out := by
    intro br δ hδ
    exact VariableResidue.Cert.sound C.lt ho.out a.property (neg a) br δ hδ
      (C.lift br) (C.residue br)
  intro a b c nz prim eq
  have hl : 2 < q := by
    have := hq.out.two_le
    obtain ⟨g,hg⟩ := ho.out
    omega
  have hv := IsCyclotomicExtension.zeta_spec p ℚ B
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp nz
  have real := real_branches hv C.lt hl sieve (VariableFields.minus E C.lt minus) norm
    (VariableMatrix.unit_detection C.lt hl C.real) prim eq hc
  obtain ⟨br,P,P₀,global⟩ := choose_points hv hab (points hv ho.out real)
  exact VariableJointModels.exclude E C.lt hv ⟨w,hw⟩ neg C.layers tests minus global

theorem excluded
    (sieve : ∀ {B : Type} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
      [IsCMField B] {v : B}, (hv : IsPrimitiveRoot v p) → Tests hv q)
    (classes : ¬ q ∣ classNumber (CyclotomicField (p*q) ℚ)) :
    Excluded p q := by
  have lt := hq.out.two_le.trans_lt C.lt
  let _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let _ : IsCyclotomicExtension {p*q} ℚ (CyclotomicField (p*q) ℚ) :=
    CyclotomicField.isCyclotomicExtension (p*q) ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField p ℚ) (S := {p}) ⟨p,rfl,lt⟩
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField (p*q) ℚ) (S := {p*q})
    ⟨p*q,rfl,lt.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  have cop := hq.out.coprime_iff_not_dvd.mpr classes
  intro a b c nz prim
  exact C.excluded_of_minus inv (CyclotomicField (p*q) ℚ) (B := CyclotomicField p ℚ)
    (sieve _) (NoInvertedClasses.of_coprime _ cop)
    (NormClasses.of_full (VariableFields.classNumber_coprime _ C.lt cop)) nz prim

#print axioms excluded_of_minus
#print axioms excluded
end Certificate

#print axioms of_scalar
#print axioms alternatives
#print axioms real_branches

end
end Proofs.Beal.VariableBranchCriterion
