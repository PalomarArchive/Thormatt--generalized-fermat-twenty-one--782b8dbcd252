module

public import Proofs.Beal.VariableSplitResidue
public import Proofs.Beal.VariableFoldedMatrix
public import Proofs.Beal.VariableAwaySlope
public import Proofs.Beal.VariableSeventeen
import Mathlib.Tactic

/-! # Local split-branch certificates at (7,7,11)

The order of 11 modulo 7 is three. In each of the three disks the final
coefficient list certifies an inverse of the shift, and the resultant
has at least one nonzero evaluation.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitExample
open VariableCusp VariableLocalRank
open VariableSeventeen (digits inverses matrix)

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 11) := ⟨by decide⟩
scoped instance : Fact (Odd 11) := ⟨by decide⟩

theorem order : orderOf (11 : ZMod 7) = 3 :=
  (orderOf_eq_iff (by decide : 0 < 3)).mpr (by decide)

theorem slope : VariableAwaySlope.Sound 7 11 :=
  VariableAwaySlope.of_check (by decide) (by decide) (indices := [0,1,2,3]) (by decide +kernel)

def real : VariableFoldedMatrix.Certificate 7 11 where
  d := digits 45 0 365860502280
  inv := inverses 39
  dual := matrix 8938
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem layers (m : ℕ) (hm : Odd m) (bnd : m+2 ≤ 11) :
    Nonempty (Layer 7 11 m) := by
  have : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 := by
    obtain ⟨k,h⟩ := hm
    omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · apply packed 7 11 1 12845283 274 2252775403 <;> decide +kernel
  · apply packed 7 11 3 15489243 274 331144100 <;> decide +kernel
  · apply packed 7 11 5 10549693 274 592379900 <;> decide +kernel
  · apply packed 7 11 7 10040283 274 1827893559 <;> decide +kernel
  · apply packed 7 11 9 15207313 274 142214292 <;> decide +kernel

def data : Branch → VariableAwayResidue.Cert
  | .axis =>
    ⟨[6,12,100,83,50,33],
     [94,67,17,88,100,50],
     [2,0,10,3,3,10],
     [7,0,3,5,5,3],
     [1,0,10,8,8,10]⟩
  | .unramified =>
    ⟨[78,35,28,21,14,7],
     [71,21,7,114,28,14],
     [9,0,1,0,0,1],
     [7,0,3,5,5,3],
     [7,0,1,7,7,1]⟩
  | .ramified =>
    ⟨[73,25,20,15,10,5],
     [68,15,5,116,20,10],
     [4,0,1,0,0,1],
     [7,0,3,5,5,3],
     [2,0,2,1,1,2]⟩

theorem lift (br : Branch) : (data br).liftCheck 7 11 br := by
  cases br <;> decide +kernel

theorem residue (br : Branch) : VariableSomeResidue.check (data br) 7 11 br := by
  cases br <;> decide +kernel

theorem shift (br : Branch) : VariableSplitResidue.shiftCheck (data br) 7 11 := by
  cases br <;> decide +kernel

#print axioms order
#print axioms slope
#print axioms real
#print axioms layers
#print axioms lift
#print axioms residue
#print axioms shift

end Proofs.Beal.VariableSplitExample
