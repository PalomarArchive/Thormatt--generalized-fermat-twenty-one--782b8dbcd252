module

public import Proofs.Beal.VariableSplitPlaceSystem
public import Proofs.Beal.VariableSplitSymbolJetHigh
public import Proofs.Beal.VariableSplitUnitFormalWeights
import Mathlib.Tactic

/-! # Only the finite base residual remains for the local obstruction -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceCutoff
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceBase VariableSplitPlaceSystem
open VariableSplitUnitFormalBase VariableSplitUnitFormalTeich VariableR203Kernel
open VariableSplitKummer VariableSplitCentered NumberField Polynomial
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

def pending := base h (canonical h)

theorem reduction (L : Type) [Field L] [NumberField L] [Algebra E L]
    [IsSplittingField E L (VariableSplitKummer.radical 29 (centered hz hξ : O))]
    (nz : pending ≠ 0) : Exclusion L :=
  system L h rfl rfl principal VariableSplitSymbolJetHigh.concrete
    (VariableSplitUnitFormalWeights.nonzero nz)

#print axioms reduction

end
end Proofs.Beal.VariableSplitPlaceCutoff
