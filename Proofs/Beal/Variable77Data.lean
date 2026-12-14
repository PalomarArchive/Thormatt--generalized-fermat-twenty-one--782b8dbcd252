module

public import Proofs.Beal.VariableJointCriterion
public import Proofs.Beal.VariableSeventeen
import Mathlib.Tactic

/-! # Local certificates for the signature (11,11,7)

The diagonal with 11 dividing the sum survives the rational tests.
All three ordinary disks have full rank. The remaining slope is treated
by the separate real-field sieve at 43.
-/

@[expose] public section
namespace Proofs.Beal.Variable77Data
open VariableCusp VariableJointCriterion VariableLocalRank VariableResidue
open VariableSeventeen (digits inverses matrix)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

scoped instance : Fact (Nat.Prime 11) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩
scoped instance : Fact (Odd 7) := ⟨by decide⟩

theorem inverts : Inverts 11 7 := ⟨5, by decide, by decide⟩

def real : VariableMatrix.Certificate 11 7 where
  d := digits 6 5 41771525
  inv := inverses 12392
  dual := matrix 28309016250590
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem layers (m : ℕ) (hm : Odd m) (bnd : m+2 ≤ 7) :
    Nonempty (Layer 11 7 m) := by
  have : m = 1 ∨ m = 3 ∨ m = 5 := by
    obtain ⟨k,h⟩ := hm
    omega
  rcases this with rfl|rfl|rfl
  · apply packed 11 7 1 1152459784 136313 668904534363309520363 <;> decide +kernel
  · apply packed 11 7 3 870704499 136313 745139492637684923173 <;> decide +kernel
  · apply packed 11 7 5 1701139377 136313 1247869738636603341223 <;> decide +kernel

def data : Branch → VariableResidue.Cert
  | .axis =>
    ⟨[7,14,0,10,31,7,7,32,4,14],
     [46,43,46,39,39,22,21,4,4,46],
     [3,0,5,3,2,2,2,2,3,5],
     [3,0,1,6,0,3,3,0,6,1],
     [1,2,0,2,1,4,5,1,0,2]⟩
  | .unramified =>
    ⟨[4,8,18,28,38,48,9,19,29,39],
     [25,1,20,39,21,40,10,29,11,30],
     [5,0,2,3,0,3,3,0,3,2],
     [3,0,1,6,0,3,3,0,6,1],
     [4,1,2,4,4,0,1,4,4,6]⟩
  | .ramified =>
    ⟨[46,43,11,28,45,13,30,47,15,32],
     [18,36,34,32,21,19,17,15,4,2],
     [3,0,2,3,0,3,3,0,3,2],
     [3,0,1,6,0,3,3,0,6,1],
     [3,6,3,0,2,3,3,4,6,3]⟩

theorem lift (br : Branch) : (data br).liftCheck 11 7 br := by
  cases br <;> decide +kernel

theorem residue (br : Branch) : (data br).residueCheck 11 7 br := by
  cases br <;> decide +kernel

#print axioms inverts
#print axioms real
#print axioms layers
#print axioms lift
#print axioms residue

end Proofs.Beal.Variable77Data
