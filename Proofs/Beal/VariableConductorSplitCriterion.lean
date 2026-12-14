module

public import Proofs.Beal.VariableConductorCriterion
public import Proofs.Beal.VariableConductorSplitModels
import Mathlib.Tactic

/-! # Signed exclusions when q divides p−1 exactly once

The extra tests for split places are a shift inverse on the axis and
an eliminant inverse at infinity. Neither the order of q modulo p nor
the three original scalar congruences is restricted in this version.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorCriterion.Certificate
open NumberField VariableWitt VariableCusp VariableDetection VariableRealFactor
open VariableMultiples VariableAwayJointUnits
open VariableTwoSubfields (B fixedAtQ minusNumerator)
open VariableRelativeClasses (numerator)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
variable (C : Certificate p q)

def Coverage : Prop :=
  C.EvenTests ∨ (VariableSplitResidue.shiftCheck C.axis p q ∧
    VariableConductorResidue.allCheck C.ram p q)

variable (cover : C.Coverage)
include C cover

theorem excluded_of_minus (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsCyclotomicExtension {p*q} ℚ E] {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K]
    (minus : NoInvertedClasses q (VariableAwayFields.j E C.range)) (norm : NormClasses q K) :
    Excluded p q := by
  rcases cover with even|⟨axis,ram⟩
  · exact C.excluded_even even E minus norm
  let L := GaloisField q (p-1)
  obtain ⟨base⟩ := VariableSplitCriterion.primitive C.range
  have hv := IsCyclotomicExtension.zeta_spec p ℚ K
  intro a b c nz prim eq
  rcases C.points E minus norm nz prim eq with ⟨P,P₀,g⟩ | ⟨r,_,P,P₀,g⟩
  · have nonzero (w : Roots p L) : VariableSplitWitt.Shift C.range .axis ho.out w.property :=
      VariableSplitResidue.shift_sound C.range ho.out w.property C.axisLift axis
    have tests := VariableSplitResidue.sound C.range ho.out base C.axisLift C.axisCheck
    exact VariableConductorAxis.Split.exclude E C.range hv .axis base C.layers nonzero tests minus g
  · exact VariableConductorSplitModels.exclude E C.range hv base C.layers minus C.dvd C.ramLift
      (fun w => VariableConductorResidue.all_good w.property ram) g

theorem excluded_of_relative_parts (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsCyclotomicExtension {p*q} ℚ E] {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K]
    (real : ¬ q ∣ numerator (F (B E C.range)) (F E))
    (minus : ¬ q ∣ minusNumerator (B E C.range))
    (norm : NormClasses q K) : Excluded p q := by
  intro a b c nz prim
  exact excluded_of_minus C cover E
    (VariableRelativeClasses.no_inverted E C.range ho.out
      (hq.out.coprime_iff_not_dvd.mpr real) (hq.out.coprime_iff_not_dvd.mpr minus))
    norm nz prim

variable (real : ¬ q ∣ numerator (F (fixedAtQ C.range)) (F (CyclotomicField (p*q) ℚ)))
    (minus : ¬ q ∣ minusNumerator (fixedAtQ C.range))
include real minus

/-- Signed exclusion using only principalization of the required norms
at conductor p, alongside the two relative class tests. -/
theorem excluded_of_relative_norm (norm : NormClasses q (CyclotomicField p ℚ)) : Excluded p q := by
  let _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let _ : IsCyclotomicExtension {p*q} ℚ (CyclotomicField (p*q) ℚ) :=
    CyclotomicField.isCyclotomicExtension (p*q) ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField p ℚ) (S := {p}) ⟨p,rfl,C.range.odd⟩
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField (p*q) ℚ) (S := {p*q})
    ⟨p*q,rfl,C.range.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  intro a b c nz prim
  exact excluded_of_relative_parts C cover (CyclotomicField (p*q) ℚ) (K := CyclotomicField p ℚ)
    real minus norm nz prim

variable (conductor : ¬ q ∣ classNumber (F (CyclotomicField p ℚ)))
include conductor

/-- Signed exclusion using three class numbers, two taken relatively. -/
theorem excluded_of_relative : Excluded p q :=
  excluded_of_relative_norm C cover real minus
    (NormClasses.of_real (hq.out.coprime_iff_not_dvd.mpr conductor))

/-- All three placements of multiples of the exponents. -/
theorem beal_of_relative {A B D x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hd : D ≠ 0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z))
    (eq : A^x + B^y = D^z) : 1 < Finset.gcd {A, B, D} id :=
  multiples (excluded_of_relative C cover real minus conductor)
    (hp.out.odd_of_ne_two C.range.odd.ne') ha hb hd sig eq

#print axioms excluded_of_minus
#print axioms excluded_of_relative_parts
#print axioms excluded_of_relative_norm
#print axioms excluded_of_relative
#print axioms beal_of_relative
end
end Proofs.Beal.VariableConductorCriterion.Certificate
