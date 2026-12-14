module

public import Proofs.Beal.VariableSplitDepthExclusion
public import Proofs.Beal.VariableSplitDepthEndpoint
public import Proofs.Beal.VariableSplitDepthChoice
import Mathlib.Tactic

/-! # Global division through every depth at conductor 203 -/

@[expose] public section
namespace Proofs.Beal.VariableSplitDepthDescent
open Polynomial NumberField
open VariableR203OrbitUnits (E O)
open VariableR203Kernel (hz hξ)
open VariableSplitUnitAction (ξ)
open VariableSplitCentered (centered)
open VariableCover VariableLocalization VariableRealFactor VariableCusp
open VariableAmbient (T Z)
open scoped VariableAmbient VariableWitt
open VariableSplitGlobalCurve VariableSplitGlobalPoint
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open VariableSplitGlobalField

variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {7} ℚ B]
    [IsCMField B] {v : B} {hv : IsPrimitiveRoot v 7} {br : Branch}
    {P P₀ : Option (F B × F B)} {a b : ℤ} (global : Global hv 29 a b br P P₀)

include global in
theorem excluded : False := by
  apply VariableSplitDepthChoice.choose
  intro M fm fin cp i solves L fl nf alg split
  exact VariableSplitGlobalCandidate.exclude global (br.depth 29 a b)
    (VariableSplitDepthExclusion.inside global solves L)
    (VariableSplitDepthEndpoint.excluded solves global)

#print axioms excluded

end
end Proofs.Beal.VariableSplitDepthDescent
