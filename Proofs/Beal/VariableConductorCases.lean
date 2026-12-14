module

public import Proofs.Beal.VariableConductorSplitCriterion
public import Proofs.Beal.VariableConductorExamples
public import Proofs.Beal.VariableConductorDigits
import Mathlib.Tactic

/-! # First examples of the conductor criterion

These are conditional applications. All matrix, slope and local checks
are discharged. The outstanding assumptions concern only ideal classes.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorCases
open NumberField VariableConductorExamples VariableConductorDigits VariableConductorCriterion
open VariableMultiples VariableRealFactor VariableDetection
open VariableTwoSubfields (fixedAtQ minusNumerator)
open VariableRelativeClasses (numerator)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

scoped instance : Fact (Odd 5) := ⟨by decide⟩
scoped instance : Fact (Odd 11) := ⟨by decide⟩

def cert11 : Certificate 11 5 where
  dvd := by decide
  exact_dvd := by decide
  sieve := ⟨1,331,3,inferInstance,_,scale11,checks11⟩
  real := real11
  layers := layers11
  axis := axis11
  axisLift := axisLift11
  axisCheck := axisCheck11
  ram := ram11
  ramLift := ramLift11

theorem cover11 : cert11.Coverage :=
  .inr ⟨axisShift11,ramAll11⟩

theorem exclude11_of_minus (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsCyclotomicExtension {11*5} ℚ E] {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {11} ℚ K]
    (minus : NoInvertedClasses 5 (VariableAwayFields.j E cert11.range))
    (norm : NormClasses 5 K) : Excluded 11 5 :=
  cert11.excluded_of_minus cover11 E minus norm

theorem exclude11_of_relative
    (real : ¬ 5 ∣ numerator (F (fixedAtQ cert11.range)) (F (CyclotomicField (11*5) ℚ)))
    (minus : ¬ 5 ∣ minusNumerator (fixedAtQ cert11.range))
    (conductor : ¬ 5 ∣ classNumber (F (CyclotomicField 11 ℚ))) :
    Excluded 11 5 :=
  cert11.excluded_of_relative cover11 real minus conductor

#print axioms cover11
#print axioms exclude11_of_minus
#print axioms exclude11_of_relative

def cert23 : Certificate 23 11 where
  dvd := by decide
  exact_dvd := by decide
  sieve := ⟨3,2069,3,inferInstance,_,scale23,checks23⟩
  real := real23
  layers := layers23
  axis := axis23
  axisLift := axisLift23
  axisCheck := axisCheck23
  ram := ram23
  ramLift := ramLift23

theorem cover23 : cert23.Coverage :=
  .inl ⟨(VariableSieveCriterion.inverts_iff_even cert23.range).mp ⟨11,by decide,by decide⟩,ramCheck23⟩

theorem exclude23_of_minus (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsCyclotomicExtension {23*11} ℚ E] {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {23} ℚ K]
    (minus : NoInvertedClasses 11 (VariableAwayFields.j E cert23.range))
    (norm : NormClasses 11 K) : Excluded 23 11 :=
  cert23.excluded_of_minus cover23 E minus norm

theorem exclude23_of_relative
    (real : ¬ 11 ∣ numerator (F (fixedAtQ cert23.range)) (F (CyclotomicField (23*11) ℚ)))
    (minus : ¬ 11 ∣ minusNumerator (fixedAtQ cert23.range))
    (conductor : ¬ 11 ∣ classNumber (F (CyclotomicField 23 ℚ))) :
    Excluded 23 11 :=
  cert23.excluded_of_relative cover23 real minus conductor

#print axioms cover23
#print axioms exclude23_of_minus
#print axioms exclude23_of_relative

end
end Proofs.Beal.VariableConductorCases
