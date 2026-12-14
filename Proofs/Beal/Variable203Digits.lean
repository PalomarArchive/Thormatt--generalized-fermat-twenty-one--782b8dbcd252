module

public import Proofs.Beal.VariableConductorResidue
import Mathlib.Tactic

/-! # The two local tests for conductor 203

The order of 7 modulo 29 is odd. The supplied inverses certify the
axis shift and the infinity eliminant at all primitive roots.
-/

@[expose] public section
namespace Proofs.Beal.Variable203Digits
open VariableAwayResidue (Cert)
open VariableConductorResidue (allCheck)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def axis29 : Cert :=
  ⟨[7,14,0,10,31,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,32,4,14],
   [25,1,25,25,25,25,25,32,22,25,25,25,25,25,18,32,25,25,25,25,25,28,18,25,25,25,25,25],
   [2,0,1,4,2,0,3,4,4,3,0,2,4,1,0,0,1,4,2,0,3,4,4,3,0,2,4,1],
   [1,0,1,4,2,2,4,1,4,1,0,1,4,2,2,2,2,4,1,0,1,4,1,4,2,2,4,1],
   [4,0,3,2,1,2,3,1,1,4,1,0,5,1,6,6,1,5,0,1,4,1,1,3,2,1,2,3]⟩

def ram29 : Cert :=
  ⟨[20,40,24,8,41,25,9,42,26,10,43,27,11,44,28,12,45,29,13,46,30,14,47,31,15,48,32,16],
   [28,7,22,37,3,18,33,48,40,6,21,36,2,17,32,24,39,5,20,35,1,16,8,23,38,4,19,34],
   [5,0,2,2,5,5,4,4,4,4,5,5,2,2,0,0,2,2,5,5,4,4,4,4,5,5,2,2],
   [],
   [1,2,0,0,3,6,6,0,4,5,2,6,2,6,2,0,3,0,3,0,4,5,2,3,3,6,2,2]⟩

theorem axisLift29 : axis29.liftCheck 29 7 .axis := by decide +kernel
theorem axisCheck29 : VariableSomeResidue.check axis29 29 7 .axis := by decide +kernel
theorem ramLift29 : ram29.liftCheck 29 7 .ramified := by decide +kernel
theorem axisShift29 : VariableSplitResidue.shiftCheck axis29 29 7 := by decide +kernel
theorem ramAll29 : allCheck ram29 29 7 := by decide +kernel

#print axioms axisLift29
#print axioms axisCheck29
#print axioms ramLift29
#print axioms axisShift29
#print axioms ramAll29

end
end Proofs.Beal.Variable203Digits
