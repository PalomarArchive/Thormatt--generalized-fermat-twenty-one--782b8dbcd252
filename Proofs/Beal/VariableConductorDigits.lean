module

public import Proofs.Beal.VariableConductorResidue
import Mathlib.Tactic

/-! # Axis and infinity tests for the conductors 55 and 253

At 55 the two inverse lists certify the axis shift and the ramified
eliminant at every primitive root. At 253 one good embedding suffices.
The two lifts and the correction digit always precede the inverse lists.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorDigits
open VariableAwayResidue (Cert)
open VariableConductorResidue (check allCheck)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def axis11 : Cert :=
  ⟨[15,5,13,3,15,15,15,15,2,17],
   [2,4,2,2,15,17,12,14,2,2],
   [3,0,1,3,0,1,1,0,3,1],
   [4,0,0,4,2,4,4,2,4,0],
   [4,0,2,2,1,2,2,1,2,2]⟩

def ram11 : Cert :=
  ⟨[14,3,11,19,2,10,18,1,9,17],
   [3,6,15,24,8,17,14,23,7,16],
   [1,0,2,2,1,1,1,1,2,2],
   [],
   [1,2,3,2,3,1,1,4,0,4]⟩

theorem axisLift11 : axis11.liftCheck 11 5 .axis := by decide +kernel
theorem axisCheck11 : VariableSomeResidue.check axis11 11 5 .axis := by decide +kernel
theorem ramLift11 : ram11.liftCheck 11 5 .ramified := by decide +kernel
theorem ramCheck11 : check ram11 11 5 := by decide +kernel

theorem axisShift11 : VariableSplitResidue.shiftCheck axis11 11 5 := by decide +kernel
theorem ramAll11 : allCheck ram11 11 5 := by decide +kernel

#print axioms axisShift11
#print axioms ramAll11

#print axioms axisLift11
#print axioms axisCheck11
#print axioms ramLift11
#print axioms ramCheck11

def axis23 : Cert :=
  ⟨[66,11,44,0,44,71,5,66,66,66,66,66,66,66,66,66,66,6,61,88,11,88],
   [22,44,44,83,22,22,22,22,22,27,77,88,77,88,17,22,22,22,22,22,82,0],
   [5,0,1,6,10,7,5,3,0,4,9,10,10,9,4,0,3,5,7,10,6,1],
   [10,0,5,3,5,0,10,2,9,9,2,10,10,2,9,9,2,10,0,5,3,5],
   []⟩

def ram23 : Cert :=
  ⟨[10,20,117,93,69,45,21,118,94,70,46,22,119,95,71,47,23,120,96,72,48,24],
   [14,28,76,3,51,99,26,74,1,49,97,24,4,52,100,27,75,2,50,98,25,73],
   [3,0,2,2,10,10,6,6,0,0,10,10,10,10,0,0,6,6,10,10,2,2],
   [],
   []⟩

theorem axisLift23 : axis23.liftCheck 23 11 .axis := by decide +kernel
theorem axisCheck23 : VariableSomeResidue.check axis23 23 11 .axis := by decide +kernel
theorem ramLift23 : ram23.liftCheck 23 11 .ramified := by decide +kernel
theorem ramCheck23 : check ram23 23 11 := by decide +kernel

#print axioms axisLift23
#print axioms axisCheck23
#print axioms ramLift23
#print axioms ramCheck23

end
end Proofs.Beal.VariableConductorDigits
