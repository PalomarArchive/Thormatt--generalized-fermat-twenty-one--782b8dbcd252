module

public import Proofs.Beal.VariableJointCriterion
public import Proofs.Beal.VariableSeventeen
import Mathlib.Tactic

/-! # Local certificates for the signature (17,17,11) -/

@[expose] public section
namespace Proofs.Beal.Variable187Data
open VariableCusp VariableJointCriterion VariableLocalRank VariableResidue
open VariableSeventeen (digits inverses matrix)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

scoped instance : Fact (Nat.Prime 17) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 11) := ⟨by decide⟩
scoped instance : Fact (Odd 11) := ⟨by decide⟩

theorem inverts : Inverts 17 11 := ⟨8, by decide, by decide⟩

theorem scalar : VariableSlope.ScalarTests 17 11 :=
  ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

def real : VariableMatrix.Certificate 17 11 where
  d := digits 43 42 99355225523695278720093410
  inv := inverses 369451642
  dual := matrix 638128740997398910786271135972825017281878490047560
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem layers (m : ℕ) (hm : Odd m) (bnd : m+2 ≤ 11) :
    Nonempty (Layer 17 11 m) := by
  have : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 := by
    obtain ⟨k,h⟩ := hm
    omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · apply packed 17 11 1 384560921343311867 6280677915 202480415074800083828840382701634413557397422056567060327259737913 <;> decide +kernel
  · apply packed 17 11 3 246718226882896516 6280677915 1817959168199730006246900684146546696728936359269129308244448748634 <;> decide +kernel
  · apply packed 17 11 5 213199788045050136 6280677915 1904273187626578260197229429610558604416752890850202622418795146176 <;> decide +kernel
  · apply packed 17 11 7 54646589508871316 6280677915 4054647149128081797276891940413302954968828363368646233457608670200 <;> decide +kernel
  · apply packed 17 11 9 158967724064361366 6280677915 1901957468308611763275450998029009612024579998550793578678746632972 <;> decide +kernel

def data : Branch → VariableResidue.Cert
  | .axis =>
    ⟨[66,11,44,0,44,71,5,66,66,66,66,6,61,88,11,88],
     [66,11,6,66,71,44,0,88,66,66,44,11,88,61,66,5],
     [9,0,2,3,4,6,2,5,10,10,5,2,6,4,3,2],
     [9,0,9,3,4,1,4,1,5,5,1,4,1,4,3,9],
     [7,3,3,1,4,4,8,5,10,4,9,6,10,10,2,0]⟩
  | .unramified =>
    ⟨[8,16,23,30,37,44,51,58,65,72,79,86,93,100,107,114],
     [99,77,56,35,14,114,91,70,49,28,7,107,84,63,42,21],
     [2,0,0,3,2,6,0,6,3,3,6,0,6,2,3,0],
     [9,0,9,3,4,1,4,1,5,5,1,4,1,4,3,9],
     [2,4,1,9,2,10,10,1,2,2,3,5,5,2,6,3]⟩
  | .ramified =>
    ⟨[107,93,111,8,26,44,62,80,98,116,13,31,49,67,85,103],
     [99,77,23,90,36,103,113,59,5,72,18,85,95,41,108,54],
     [10,0,0,3,2,6,0,6,3,3,6,0,6,2,3,0],
     [9,0,9,3,4,1,4,1,5,5,1,4,1,4,3,9],
     [9,7,1,7,4,8,6,0,2,5,7,1,10,3,0,6]⟩

theorem lift (br : Branch) : (data br).liftCheck 17 11 br := by
  cases br <;> decide +kernel

theorem residue (br : Branch) : (data br).residueCheck 17 11 br := by
  cases br <;> decide +kernel

#print axioms inverts
#print axioms scalar
#print axioms real
#print axioms layers
#print axioms lift
#print axioms residue
end Proofs.Beal.Variable187Data
