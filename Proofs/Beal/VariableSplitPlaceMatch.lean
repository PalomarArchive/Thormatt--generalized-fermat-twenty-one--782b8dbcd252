module

public import Proofs.Beal.VariableSplitPlaceRowLog
public import Proofs.Beal.VariableSplitPlaceGridBase
public import Proofs.Beal.VariableSplitPlaceTableTerms
import Mathlib.Tactic

/-! # The 260 evaluations represent the actual local characters -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceMatch
open VariableR203OrbitUnits VariableSplitPlaceGridBase VariableSplitPlaceEvalRows
open VariableSplitUnitObstruction VariableSplitSingleBoundary
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

theorem valid : Valid f := by
  intro n e d hd
  obtain ⟨hi,_,_,hm⟩ := valid_row n
  have h : ¬7∣e*(rows.get n).1 := by
    intro he
    rcases (show Nat.Prime 7 by decide).dvd_mul.mp he with he | he
    · rcases hd with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> revert he <;> decide
    · exact hi he
  have b : (rows.get n).2.2.1+1<29 := by omega
  have u := VariableSplitUnitFormalIntegral.units (d,n)
  dsimp only
  rw [VariableSplitPlacePairs.translate n e d hd] at u ⊢
  exact VariableSplitPlaceTableTerms.terms
    (VariableSplitPlacePairs.left _ _ _ h) (VariableSplitPlacePairs.right _ _ _)
    (VariableSplitPlacePairs.pair _ _ _ h) u.1 u.2
    (VariableSplitPlaceRowLog.left _ _ _ h b) (VariableSplitPlaceRowLog.right _ _ _ b)

#print axioms valid

end
end Proofs.Beal.VariableSplitPlaceMatch
