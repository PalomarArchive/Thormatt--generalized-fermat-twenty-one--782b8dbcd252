module

public import Proofs.Beal.VariableConductorBound253
public import Proofs.Beal.VariableConductorRealCover
public import Proofs.Beal.VariableConductorImaginaryCover
import Mathlib.Tactic

/-! # Conductor 253 class estimates

In both degree-ten subfields the class group has exponent dividing six.
Only the resulting coprimality with eleven enters the global proof.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorEstimates
open NumberField VariableConductorBound253 VariableConductorTwo VariableConductorCases
open VariableAwayFields VariableConductorGenerator
open scoped VariableConductorNormData
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {23*11} ℚ E]
    (h : Range 23 11) (odd : Odd 11)

theorem bounds :
    Estimate (realField E h odd) ∧ Estimate (imaginaryField E h odd) :=
  estimates E h odd (fun hp => VariableConductorRealCover.covers hp)
    (fun hp => VariableConductorImaginaryCover.covers hp)

theorem tests : Tests E h odd :=
  ⟨(bounds E h odd).1.1,(bounds E h odd).2.1⟩

theorem no_inverted : VariableDetection.NoInvertedClasses 11 (j E h) :=
  VariableConductorTwo.no_inverted E h (VariableConductorTame.generator (by decide)) (by decide)
    VariableConductorNormData.cert23 (by decide) (tests E h (by decide))

#print axioms bounds
#print axioms tests
#print axioms no_inverted
end
end Proofs.Beal.VariableConductorEstimates
