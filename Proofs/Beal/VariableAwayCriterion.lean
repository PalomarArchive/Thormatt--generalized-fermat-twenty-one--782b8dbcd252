module

public import Proofs.Beal.VariableBranchCriterion
public import Proofs.Beal.VariableAwaySlope
public import Proofs.Beal.VariableDiagonalSieve
public import Proofs.Beal.VariableAwayResidue
public import Proofs.Beal.VariableFoldedMatrix
public import Proofs.Beal.VariableAwayJointModels
import Mathlib.Tactic

/-! # A criterion with no ordering on the two odd primes

The conductor and exponent must be distinct. We use a residue power
acting by inversion, a finite slope certificate, unit and tangent ranks,
the three local disk tests, branch obstructions and a class-group test.
Every scalar failure may instead be discharged by a power obstruction.
-/

@[expose] public section
namespace Proofs.Beal.VariableAwayCriterion

open NumberField VariableWitt VariableCusp VariableDetection VariableRealFactor
open VariableMultiples VariableAwayJointUnits VariableRealUnit VariableQuotient
open VariableSubstitution VariableSlopeSieve
open VariableJointCriterion (Inverts)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [NumberField K] [IsCMField K] {z : K} (hz : IsPrimitiveRoot z p)


open VariableAwayFields (Range)
open VariableBranchCriterion (scale_of_coprime)

omit [IsCMField K] in
theorem of_scalar (hl : 2 < q) (ht : VariableSlope.ScalarTests p q) :
    VariableDiagonalSieve.Tests hz q :=
  VariableDiagonalSieve.of_tests hz (VariableBranchCriterion.of_scalar hz hl ht)

theorem coprime_pred (h : Range p q) (inv : Inverts p q) : (q-1).Coprime p := by
  apply Nat.Coprime.symm
  apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨n,_,hn⟩ := inv
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hq.out.one_le, Nat.cast_one, sub_eq_zero] at hd
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, hd, one_pow, Nat.cast_one,
      one_add_one_eq_two, ← Nat.cast_ofNat (R := ZMod p), ZMod.natCast_eq_zero_iff] at hn
  exact Nat.not_dvd_of_pos_of_lt (by decide) h.odd hn

section Roots
variable [IsCyclotomicExtension {p} ℚ K]
include hz

theorem alternatives (h : Range p q) (hl : 2 < q) (inv : Inverts p q)
    (slope : VariableAwaySlope.Sound p q) (sieve : VariableDiagonalSieve.Tests hz q)
    (minus : NoInvertedClasses q K) (classes : NormClasses q K) (detect : UnitDetection q K)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p = c^q) (hc : c ≠ 0) :
    VariableSum.Alternatives p q a b := by
  have hpo := hp.out.odd_of_ne_two h.odd.ne'
  have hqo := hq.out.odd_of_ne_two hl.ne'
  obtain ⟨hab,e,u,_,cases,hs,ram,_,_,hu,_⟩ := VariableSum.integer_factors hpo hqo hg he hc
  have cop := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  have hy := quotient_power hpo hqo cop hz minus hg he hc
  have hd := VariableAwayFrobenius.cross_dvd hz h.ne (coprime_pred h inv) hab hy
  have hf := slope hab cases he hs hd
  have split := VariableScalarLift.integer_branches hl (hq.out.coprime_iff_not_dvd.mp cop)
    hab cases he hs hf
  refine ⟨hab,e,u,cases,hs,ram,hu,?_⟩
  rcases split with ⟨rfl,ha,bad⟩ | ⟨ha,bad⟩ | good
  · rw [mul_one] at hs
    exact (rule_out_axis hz (sieve.axis bad) hpo cop classes detect hab he (ram.mp rfl) hs ha).elim
  · rcases cases with rfl|rfl
    · have hram : ¬ (p:ℤ) ∣ a+b := fun d => Nat.zero_ne_one (ram.mpr d)
      simp only [mul_zero,pow_zero,one_mul] at hs
      exact (VariableDiagonalSieve.rule_out_equal hz (sieve.diagonal bad)
        hpo cop classes detect hab he hram hs ha).elim
    rw [mul_one] at hs
    exact (rule_out_equal hz (sieve.ramified bad) hpo cop classes detect hab he (ram.mp rfl) hs ha).elim
  exact good

theorem real_branches (h : Range p q) (hl : 2 < q) (inv : Inverts p q)
    (slope : VariableAwaySlope.Sound p q) (sieve : VariableDiagonalSieve.Tests hz q)
    (minus : NoInvertedClasses q K) (classes : NormClasses q K) (detect : UnitDetection q K)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p = c^q) (hc : c ≠ 0) :
    RealBranches hz q a b := by
  obtain ⟨hab,e,u,cases,hs,ram,hu,branches⟩ :=
    alternatives hz h hl inv slope sieve minus classes detect hg he hc
  have hpo := hp.out.odd_of_ne_two h.odd.ne'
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
  range : Range p q
  slope : VariableAwaySlope.Sound p q
  real : VariableFoldedMatrix.Certificate p q
  layers : ∀ m : ℕ, Odd m → m+2 ≤ q → Nonempty (VariableLocalRank.Layer p q m)
  data : Branch → VariableAwayResidue.Cert
  lift : ∀ br, (data br).liftCheck p q br
  residue : ∀ br, (data br).residueCheck p q br

/-- Existing certificates in the previous range can be reused unchanged. -/
def of_previous (hl : 2 < q) (C : VariableBranchCriterion.Certificate p q) : Certificate p q where
  range := ⟨C.lt.ne,hl.trans C.lt⟩
  slope := VariableAwaySlope.of_lt hl C.lt
  real := VariableFoldedMatrix.Certificate.of_lt C.lt C.real
  layers := C.layers
  data br := VariableAwayResidue.ofOriginal (C.data br)
  lift br := by rw [VariableAwayResidue.liftCheck_ofOriginal C.lt]; exact C.lift br
  residue br := by rw [VariableAwayResidue.residueCheck_ofOriginal C.lt]; exact C.residue br

namespace Certificate
variable (C : Certificate p q) (inv : Inverts p q)
include C inv

theorem excluded_of_minus (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsCyclotomicExtension {p*q} ℚ E] {B : Type*} [Field B] [NumberField B] [IsCMField B]
    [IsCyclotomicExtension {p} ℚ B]
    (sieve : VariableDiagonalSieve.Tests (IsCyclotomicExtension.zeta_spec p ℚ B) q)
    (minus : NoInvertedClasses q (VariableAwayFields.j E C.range)) (norm : NormClasses q B) :
    Excluded p q := by
  obtain ⟨n,hn,hd⟩ := inv
  obtain ⟨w,hw,_⟩ := residue_root q hn hd
  let L := GaloisField q (2*n)
  let j := iterateFrobenius L q n
  have neg (a : Roots p L) : j a.val = a.val⁻¹ := frobenius_inverts q a.property hd
  have tests (a : Roots p L) : VariableAwayJointDisk.Tests C.range a.property (neg a) ho.out := by
    intro br δ hδ
    exact VariableAwayResidue.Cert.sound C.range.ne C.range.odd ho.out a.property (neg a) br δ hδ
      (C.lift br) (C.residue br)
  intro a b c nz prim eq
  have hl : 2 < q := by
    have := hq.out.two_le
    obtain ⟨g,hg⟩ := ho.out
    omega
  have hv := IsCyclotomicExtension.zeta_spec p ℚ B
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp nz
  have real := real_branches hv C.range hl ⟨n,hn,hd⟩ C.slope sieve (VariableAwayFields.minus E C.range minus) norm
    (VariableFoldedMatrix.unit_detection C.range.ne C.range.odd hl C.real) prim eq hc
  obtain ⟨br,P,P₀,global⟩ := choose_points hv hab (points hv ho.out real)
  exact VariableAwayJointModels.exclude E C.range hv ⟨w,hw⟩ neg C.layers tests minus global

theorem excluded
    (sieve : ∀ {B : Type} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
      [IsCMField B] {v : B}, (hv : IsPrimitiveRoot v p) → VariableDiagonalSieve.Tests hv q)
    (classes : ¬ q ∣ classNumber (CyclotomicField (p*q) ℚ)) :
    Excluded p q := by
  have lt := C.range.odd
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
    (NormClasses.of_full (VariableAwayFields.classNumber_coprime _ C.range cop)) nz prim

#print axioms excluded_of_minus
#print axioms excluded
end Certificate

#print axioms coprime_pred
#print axioms of_previous
#print axioms of_scalar
#print axioms alternatives
#print axioms real_branches

end
end Proofs.Beal.VariableAwayCriterion
