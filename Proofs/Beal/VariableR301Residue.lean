module

public import Proofs.Beal.VariableR301UnitDetection
public import Proofs.Beal.VariableR301UnitFormalWeights
public import Proofs.Beal.VariableR301PlaceGridRow
import Mathlib.Tactic

/-! # Both detected weights at the completion above four -/

@[expose] public section
namespace Proofs.Beal.VariableR301Residue
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableR301Centered (Good seven nine)
open VariableR301PlaceBase (h)
open VariableR301PlaceLocal (Ω)
open VariableR301DefectAway (Detection)
open scoped VariableR301GlobalField

theorem nonzero (m : ℕ) (hm : Good m) : (h m hm).Nonzero Ω :=
  VariableR301UnitFormalWeights.nonzero m hm (VariableR301PlaceGridRow.nonzero m hm)

theorem detect (m : ℕ) (hm : Good m) : Detection m :=
  VariableR301UnitDetection.detection m hm (nonzero m hm)

theorem both : Detection 7 ∧ Detection 9 := ⟨detect 7 seven,detect 9 nine⟩

#print axioms nonzero
#print axioms detect
#print axioms both

end
end Proofs.Beal.VariableR301Residue
