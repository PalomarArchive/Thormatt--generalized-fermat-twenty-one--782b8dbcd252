module

public import Proofs.Beal.VariableSplitPlaceMatch
public import Proofs.Beal.VariableSplitPlaceEvalResult
public import Proofs.Beal.VariableSplitPlaceCutoff
import Mathlib.Tactic

/-! # The exact local residue on the 130 signed differences -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceResidueValue
open VariableR203OrbitUnits VariableSplitPlaceGridBase VariableSplitPlaceEvalRows VariableSplitPlaceCutoff
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

theorem value : pending = 406 := by
  rw [pending,correct f VariableSplitPlaceMatch.valid,VariableSplitPlaceEvalResult.result]
  rfl

theorem nonvanishing : pending ≠ 0 :=
  nonzero f VariableSplitPlaceMatch.valid VariableSplitPlaceEvalResult.check

#print axioms value
#print axioms nonvanishing

end
end Proofs.Beal.VariableSplitPlaceResidueValue
