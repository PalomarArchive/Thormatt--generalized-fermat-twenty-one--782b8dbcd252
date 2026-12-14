module

public import Proofs.Beal.VariableSplitPlaceResidueValue
import Mathlib.Tactic

/-! # The unconditional signed obstruction for the conductor 203 cover -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceObstruction
open VariableR203OrbitUnits VariableSplitPlaceSystem VariableR203Kernel VariableSplitCentered
open Polynomial NumberField
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- Over the splitting field of the distinguished unit, take the actual
local embedding, commuting lifts and distinguished primes simultaneously.
The prohibited virtual classes are specified by `VariableSplitUnitFinal.Blocked`. -/
theorem obstruction (L : Type) [Field L] [NumberField L] [Algebra E L]
    [IsSplittingField E L (VariableSplitKummer.radical 29 (centered hz hξ : O))] :
    Exclusion L :=
  VariableSplitPlaceCutoff.reduction L VariableSplitPlaceResidueValue.nonvanishing

#print axioms obstruction

end
end Proofs.Beal.VariableSplitPlaceObstruction
