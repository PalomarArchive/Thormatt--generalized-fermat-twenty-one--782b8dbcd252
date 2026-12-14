module

public import Proofs.Beal.VariableSplitUnitOrbit
import Mathlib.Tactic

/-! # The global exterior identity at (7,7,29)

All 130 signed rows and all 56 translates give the exterior product
of the actual centered line generator and the unit D₄. This is an
identity tested against arbitrary additive characters of Eˣ.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitBoundary
open VariableSplitUnitObstruction VariableSplitUnitTorsion VariableSplitUnitWord
open VariableSplitUnitAction VariableSplitSingleBoundary VariableSplitUnitOrbit
open VariableSplitUnitAnchor
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

theorem exterior : Exterior := by
  intro φ ψ h k
  change ∑ v : Δ × Index, a v * raw φ ψ (rows.get v.2) v.1 =
    φ T * ψ (VariableSplitUnitTarget.D4:VariableR203OrbitUnits.E) -
    φ (VariableSplitUnitTarget.D4:VariableR203OrbitUnits.E) * ψ T
  rw [lhs h k,left h,left k,right h,right k]
  ring

#print axioms exterior
end
end Proofs.Beal.VariableSplitUnitBoundary
