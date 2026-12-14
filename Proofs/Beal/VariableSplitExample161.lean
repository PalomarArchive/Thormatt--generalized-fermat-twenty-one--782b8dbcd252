module

public import Proofs.Beal.VariableSplitResidue
public import Proofs.Beal.VariableFoldedMatrix
public import Proofs.Beal.VariableAwaySlope
public import Proofs.Beal.VariableSeventeen
import Mathlib.Tactic

/-! # Local split-branch certificates at (7,7,23)

The order of 23 modulo 7 is three. In each of the three disks the final
coefficient list certifies an inverse of the shift, and the resultant
has at least one nonzero evaluation.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitExample161
open VariableCusp VariableLocalRank
open VariableSeventeen (digits inverses matrix)

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 23) := ⟨by decide⟩
scoped instance : Fact (Odd 23) := ⟨by decide⟩

theorem order : orderOf (23 : ZMod 7) = 3 :=
  (orderOf_eq_iff (by decide : 0 < 3)).mpr (by decide)

theorem slope : VariableAwaySlope.Sound 7 23 :=
  VariableAwaySlope.of_check (by decide) (by decide) (indices := [0,1]) (by decide +kernel)

theorem scalar : VariableSlope.ScalarTests 7 23 :=
  ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

def real : VariableFoldedMatrix.Certificate 7 23 where
  d := digits 127075 127074 3386978890153893830779691562074
  inv := inverses 39
  dual := matrix 106820
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem layers (m : ℕ) (hm : Odd m) (bnd : m+2 ≤ 23) :
    Nonempty (Layer 7 23 m) := by
  have : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 ∨
      m = 13 ∨ m = 15 ∨ m = 17 ∨ m = 19 ∨ m = 21 := by
    obtain ⟨k,h⟩ := hm
    omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply packed 7 23 1 640163439 274 1762154731483 <;> decide +kernel
  · apply packed 7 23 3 2318973781 274 1543009227487 <;> decide +kernel
  · apply packed 7 23 5 994960519 274 810190544652 <;> decide +kernel
  · apply packed 7 23 7 767285819 274 502210389688 <;> decide +kernel
  · apply packed 7 23 9 1549292121 274 278881285627 <;> decide +kernel
  · apply packed 7 23 11 1298806435 274 1086606419776 <;> decide +kernel
  · apply packed 7 23 13 2720707421 274 743026979421 <;> decide +kernel
  · apply packed 7 23 15 2116227677 274 652332236734 <;> decide +kernel
  · apply packed 7 23 17 1629477918 274 1105484702845 <;> decide +kernel
  · apply packed 7 23 19 452977341 274 299780010319 <;> decide +kernel
  · apply packed 7 23 21 3019467531 274 1157953585072 <;> decide +kernel

def data : Branch → VariableAwayResidue.Cert
  | .axis =>
    ⟨[276,23,104,242,310,448],
     [34,68,310,206,391,287],
     [6,0,14,22,22,14],
     [14,0,7,10,10,7],
     [15,0,3,7,7,3]⟩
  | .unramified =>
    ⟨[64,128,314,500,157,343],
     [93,186,157,372,343,29],
     [3,0,16,11,11,16],
     [14,0,7,10,10,7],
     [14,0,22,7,7,22]⟩
  | .ramified =>
    ⟨[326,123,310,497,155,342],
     [358,187,155,374,342,32],
     [17,0,16,11,11,16],
     [14,0,7,10,10,7],
     [6,0,8,15,15,8]⟩

theorem lift (br : Branch) : (data br).liftCheck 7 23 br := by
  cases br <;> decide +kernel

theorem residue (br : Branch) : VariableSomeResidue.check (data br) 7 23 br := by
  cases br <;> decide +kernel

theorem shift (br : Branch) : VariableSplitResidue.shiftCheck (data br) 7 23 := by
  cases br <;> decide +kernel

#print axioms order
#print axioms slope
#print axioms scalar
#print axioms real
#print axioms layers
#print axioms lift
#print axioms residue
#print axioms shift

end Proofs.Beal.VariableSplitExample161
