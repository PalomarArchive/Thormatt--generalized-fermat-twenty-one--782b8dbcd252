module

public import Proofs.Beal.VariableR301UnitOrbit
import Mathlib.Tactic

/-! # The global exterior identity at (7,7,43)

All 195 signed rows and all 84 translates give the exterior product
of the actual centered line generator and the unit D. This is an
identity tested against arbitrary additive characters of Eˣ.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitBoundary
open VariableR301UnitObstruction VariableR301UnitTorsion VariableR301UnitWord
open VariableR301UnitAction VariableR301CubicData VariableR301UnitOrbit
open VariableR301UnitAnchor
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

theorem exterior {m : ℕ} (hm : VariableR301Centered.Good m) : Exterior m := by
  intro φ ψ h k
  change ∑ v : Δ × Index m, a m v * raw φ ψ ((rows m).get v.2) v.1 =
    φ (T m) * ψ (VariableR301BranchUnit.D:VariableOrbitUnits.E 301) -
    φ (VariableR301BranchUnit.D:VariableOrbitUnits.E 301) * ψ (T m)
  rw [lhs hm h k,left m h,left m k,right h,right k]
  ring

#print axioms exterior
end
end Proofs.Beal.VariableR301UnitBoundary
