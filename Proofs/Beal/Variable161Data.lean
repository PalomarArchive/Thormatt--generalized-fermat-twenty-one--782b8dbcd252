module

public import Proofs.Beal.VariableJointCriterion
public import Proofs.Beal.VariableSeventeen
import Mathlib.Tactic

/-! # Local certificates for the signature (23,23,7) -/

@[expose] public section
namespace Proofs.Beal.Variable161Data
open VariableCusp VariableJointCriterion VariableLocalRank VariableResidue
open VariableSeventeen (digits inverses matrix)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

scoped instance : Fact (Nat.Prime 23) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩
scoped instance : Fact (Odd 7) := ⟨by decide⟩

theorem inverts : Inverts 23 7 := ⟨11, by decide, by decide⟩

theorem scalar : VariableSlope.ScalarTests 23 7 :=
  ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

def real : VariableMatrix.Certificate 23 7 where
  d := digits 10 9 9166190916619091661909
  inv := inverses 38434179409905
  dual := matrix 2202216541050366115415175425938041364861302380886113302834404240156995757211116611224
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem layers (m : ℕ) (hm : Odd m) (bnd : m+2 ≤ 7) :
    Nonempty (Layer 23 7 m) := by
  have : m = 1 ∨ m = 3 ∨ m = 5 := by
    obtain ⟨k,h⟩ := hm
    omega
  rcases this with rfl|rfl|rfl
  · apply packed 23 7 1 3801220447173058917 883986126427816 307137266161444257779020226715832715974252981505793103614946659854975571056745409390732687765634264033 <;> decide +kernel
  · apply packed 23 7 3 469448947261928382 883986126427816 428936981714369762995189090371914760321580773023070031046107561860109042018957076368570081352954966626 <;> decide +kernel
  · apply packed 23 7 5 440137466907615708 883986126427816 951337041716162143552731605407002888499268370569864693110990320055770579894280275349237797591993010561 <;> decide +kernel

def data : Branch → VariableResidue.Cert
  | .axis =>
    ⟨[7,14,0,10,31,7,7,7,7,7,7,7,7,7,7,7,7,7,7,32,4,14],
     [0,0,46,0,0,24,0,7,0,7,0,0,0,0,42,0,42,0,25,0,0,3],
     [1,0,1,6,3,3,6,1,0,6,1,4,4,1,6,0,1,6,3,3,6,1],
     [1,0,0,1,0,3,1,6,3,1,6,3,3,6,1,3,6,1,3,0,1,0],
     [1,2,2,3,5,6,1,5,6,1,1,1,1,1,1,3,4,1,3,4,6,0]⟩
  | .unramified =>
    ⟨[35,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],
     [26,3,42,6,45,9,48,12,2,41,5,44,8,47,11,1,40,4,43,7,46,10],
     [6,0,3,0,2,2,0,3,0,1,2,3,3,2,1,0,3,0,2,2,0,3],
     [1,0,0,1,0,3,1,6,3,1,6,3,3,6,1,3,6,1,3,0,1,0],
     [0,0,2,4,4,3,5,5,5,2,5,4,3,2,5,2,2,2,4,3,3,5]⟩
  | .ramified =>
    ⟨[35,21,13,5,46,38,30,22,14,6,47,39,31,23,15,7,48,40,32,24,16,8],
     [12,24,42,48,17,23,41,47,16,34,40,9,15,33,39,8,26,32,1,7,25,31],
     [0,0,3,0,2,2,0,3,0,1,2,3,3,2,1,0,3,0,2,2,0,3],
     [1,0,0,1,0,3,1,6,3,1,6,3,3,6,1,3,6,1,3,0,1,0],
     [5,3,0,3,1,2,4,4,2,6,0,5,5,3,4,1,6,6,1,2,0,3]⟩

theorem lift (br : Branch) : (data br).liftCheck 23 7 br := by
  cases br <;> decide +kernel

theorem residue (br : Branch) : (data br).residueCheck 23 7 br := by
  cases br <;> decide +kernel

#print axioms inverts
#print axioms scalar
#print axioms real
#print axioms layers
#print axioms lift
#print axioms residue
end Proofs.Beal.Variable161Data
