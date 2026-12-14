module

public import Proofs.Beal.VariableSplitModels
public import Proofs.Beal.VariableSplitResidue
public import Proofs.Beal.VariableTwoSubfieldCriterion
public import Proofs.Beal.VariableBothFrobenius
import Mathlib.Tactic

/-! # A variable-prime criterion including odd residue order

An even residue order permits the nonsplit argument. A second route
uses the rational branches and asks that their generator be detected
at every place. On either route a single good resultant per branch
suffices, while the derivative rank uses all embeddings simultaneously.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitCriterion

open NumberField VariableWitt VariableCusp VariableDetection VariableRealFactor
open VariableMultiples VariableAwayJointUnits VariableRealUnit VariableQuotient
open VariableSubstitution VariableSlopeSieve
open VariableSieveCriterion (Branches)
open VariableTwoSubfields (branchTests minusNumerator fixedAtQ no_inverted_of_minus norm_classes)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [NumberField K] [IsCMField K] {z : K} (hz : IsPrimitiveRoot z p)


open VariableAwayFields (Range)
open VariableBranchCriterion (scale_of_coprime)

section Roots
variable [IsCyclotomicExtension {p} ℚ K]
include hz

theorem alternatives (h : Range p q) (hl : 2 < q)
    (slope : VariableAwaySlope.Sound p q) (sieve : VariableDiagonalSieve.Tests hz q)
    (minus : NoInvertedClasses q K) (classes : NormClasses q K) (detect : UnitDetection q K)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p = c^q) (hc : c ≠ 0) :
    VariableSum.Alternatives p q a b := by
  have hpo := hp.out.odd_of_ne_two h.odd.ne'
  have hqo := hq.out.odd_of_ne_two hl.ne'
  obtain ⟨hab,e,u,_,cases,hs,ram,_,_,hu,_⟩ := VariableSum.integer_factors hpo hqo hg he hc
  have cop := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  have hy := quotient_power hpo hqo cop hz minus hg he hc
  have hd := VariableBothFrobenius.cross_dvd hz h.ne h.odd hab hy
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

theorem real_branches (h : Range p q) (hl : 2 < q)
    (slope : VariableAwaySlope.Sound p q) (sieve : VariableDiagonalSieve.Tests hz q)
    (minus : NoInvertedClasses q K) (classes : NormClasses q K) (detect : UnitDetection q K)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p = c^q) (hc : c ≠ 0) :
    RealBranches hz q a b := by
  obtain ⟨hab,e,u,cases,hs,ram,hu,branches⟩ :=
    alternatives hz h hl slope sieve minus classes detect hg he hc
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

theorem primitive (h : Range p q) : Nonempty (Roots p (GaloisField q (p-1))) := by
  have divides : p ∣ Nat.card (GaloisField q (p-1))ˣ := by
    rw [Nat.card_units, GaloisField.card q (p-1) (Nat.sub_ne_zero_of_lt hp.out.one_lt)]
    exact Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hp.out
      ((Nat.coprime_primes hq.out hp.out).mpr h.ne))
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G:=(GaloisField q (p-1))ˣ) p divides
  exact ⟨⟨u,IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hu)⟩⟩

variable [ho : Fact (Odd q)] (C : VariableSomeCriterion.Certificate p q)

def Coverage : Prop :=
  Even (orderOf (q : ZMod p)) ∨ ∀ br, VariableSplitResidue.shiftCheck (C.data br) p q

variable (cover : Coverage C)
include C cover

theorem excluded_of_minus (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsCyclotomicExtension {p*q} ℚ E] {B : Type*} [Field B] [NumberField B] [IsCMField B]
    [IsCyclotomicExtension {p} ℚ B]
    (sieve : Branches (IsCyclotomicExtension.zeta_spec p ℚ B) q)
    (minus : NoInvertedClasses q (VariableAwayFields.j E C.range)) (norm : NormClasses q B) :
    Excluded p q := by
  rcases cover with even | shift
  · exact C.excluded_of_minus even E sieve minus norm
  let L := GaloisField q (p-1)
  obtain ⟨base⟩ := primitive C.range
  have nonzero (br : Branch) (w : Roots p L) : VariableSplitWitt.Shift C.range br ho.out w.property :=
    VariableSplitResidue.shift_sound C.range ho.out w.property (C.lift br) (shift br)
  have tests (br : Branch) : ∃ a : Roots p L, VariableSplitWitt.TestAt C.range br ho.out a.property :=
    VariableSplitResidue.sound C.range ho.out base (C.lift br) (C.residue br)
  intro a b c nz prim eq
  have hl : 2 < q := by
    have := hq.out.two_le
    obtain ⟨g,hg⟩ := ho.out
    omega
  have hv := IsCyclotomicExtension.zeta_spec p ℚ B
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp nz
  have detect : UnitDetection q B :=
    VariableFoldedMatrix.unit_detection C.range.ne C.range.odd hl C.real
  have branch : VariableDiagonalSieve.Tests hv q :=
    ⟨VariableUnitBoundary.coprime hv C.range.ne hl detect,
      sieve.diagonal,sieve.axis,sieve.ramified⟩
  have real := real_branches hv C.range hl C.slope branch (VariableAwayFields.minus E C.range minus) norm
    detect prim eq hc
  obtain ⟨br,P,P₀,global⟩ := choose_points hv hab (points hv ho.out real)
  exact VariableSplitModels.exclude E C.range hv base C.layers nonzero tests minus global

theorem excluded
    (sieve : branchTests p q)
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
  exact excluded_of_minus C cover (CyclotomicField (p*q) ℚ) (B := CyclotomicField p ℚ)
    sieve (NoInvertedClasses.of_coprime _ cop)
    (NormClasses.of_full (VariableAwayFields.classNumber_coprime _ C.range cop)) nz prim


/-- The two-subfield test with arbitrary models for the cyclotomic fields. -/
theorem excluded_of_parts (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsCyclotomicExtension {p*q} ℚ E] {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K]
    (sieve : Branches (IsCyclotomicExtension.zeta_spec p ℚ K) q)
    (real : ¬ q ∣ classNumber (F E))
    (minus : ¬ q ∣ minusNumerator (VariableTwoSubfields.B E C.range)) : Excluded p q := by
  have hc := hq.out.coprime_iff_not_dvd.mpr real
  intro a b c nz prim
  exact excluded_of_minus C cover E sieve
    (no_inverted_of_minus E C.range ho.out hc (hq.out.coprime_iff_not_dvd.mpr minus))
    (norm_classes E C.range hc K) nz prim

variable (sieve : branchTests p q)
    (real : ¬ q ∣ classNumber (F (CyclotomicField (p*q) ℚ)))
    (minus : ¬ q ∣ minusNumerator (fixedAtQ C.range))
include sieve real minus

/-- Signed nonzero primitive exclusion for the two-subfield criterion. -/
theorem excluded_of_subfields : Excluded p q := by
  let _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let _ : IsCyclotomicExtension {p*q} ℚ (CyclotomicField (p*q) ℚ) :=
    CyclotomicField.isCyclotomicExtension (p*q) ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField p ℚ) (S := {p}) ⟨p,rfl,C.range.odd⟩
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField (p*q) ℚ) (S := {p*q})
    ⟨p*q,rfl,C.range.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  intro a b c nz prim
  exact excluded_of_parts C cover (CyclotomicField (p*q) ℚ) (K := CyclotomicField p ℚ)
    sieve real minus nz prim


#print axioms alternatives
#print axioms real_branches
#print axioms primitive
#print axioms excluded_of_minus
#print axioms excluded
#print axioms excluded_of_parts
#print axioms excluded_of_subfields

end
end Proofs.Beal.VariableSplitCriterion
