module

public import Proofs.Beal.VariableR301PlaceBase
public import Proofs.Beal.VariableR301PlaceCutoff
import Mathlib.Tactic

/-! # The local cutoff for both exceptional characters -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceSmall
open VariableR301PlaceBase VariableR301PlaceLocal VariableR301PlaceWindow
open scoped VariableR301GlobalField
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

theorem small (m : ℕ) (hm : m=7 ∨ m=9) : (h m hm).Small Ω :=
  VariableR301PlaceCutoff.cutoff hm (main m hm) (low m hm) (h m hm) rfl rfl
    (principal m hm) rfl rfl

#print axioms small
end
end Proofs.Beal.VariableR301PlaceSmall
