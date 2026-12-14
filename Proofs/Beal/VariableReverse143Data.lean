module

public import Proofs.Beal.VariableFoldedMatrix
public import Proofs.Beal.VariableAwayResidue
public import Proofs.Beal.VariableJointCriterion
public import Proofs.Beal.VariableSeventeen
import Mathlib.Tactic

/-! # Local certificates for the signature (11,11,13)

The unit differences include every binomial contribution modulo 11.
The derivative tests include all six odd layers through 11. The separate
slope condition and class-number input are not assumed here.
-/

@[expose] public section
namespace Proofs.Beal.VariableReverse143Data
open VariableCusp VariableJointCriterion VariableLocalRank
open VariableSeventeen (digits inverses matrix)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

scoped instance : Fact (Nat.Prime 11) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 13) := ⟨by decide⟩
scoped instance : Fact (Odd 13) := ⟨by decide⟩

theorem inverts : Inverts 11 13 := ⟨5, by decide, by decide⟩

theorem scalar : VariableSlope.ScalarTests 11 13 :=
  ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

def real : VariableFoldedMatrix.Certificate 11 13 where
  d := digits 315 0 3020407935829836333297044760
  inv := inverses 12392
  dual := matrix 151738991554501847
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem layers (m : ℕ) (hm : Odd m) (bnd : m+2 ≤ 13) :
    Nonempty (Layer 11 13 m) := by
  have : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 := by
    obtain ⟨k,h⟩ := hm
    omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl
  · apply packed 11 13 1 311138957285 136313 3526732863020771138969944495 <;> decide +kernel
  · apply packed 11 13 3 366353303537 136313 935911263351640127905389180 <;> decide +kernel
  · apply packed 11 13 5 346609510793 136313 2097521268070216047761902437 <;> decide +kernel
  · apply packed 11 13 7 395643157780 136313 4313218352132533463023833839 <;> decide +kernel
  · apply packed 11 13 9 335184827549 136313 4922938725465851815745804715 <;> decide +kernel
  · apply packed 11 13 11 357258907889 136313 5261862989148499710381621472 <;> decide +kernel

def data : Branch → VariableAwayResidue.Cert
  | .axis =>
    ⟨[130,91,13,91,110,84,7,150,0,78],
     [46,92,7,66,98,85,7,163,26,85],
     [12,0,0,6,12,1,1,12,6,0],
     [12,0,8,6,10,5,5,10,6,8],
     [8,3,9,12,10,11,5,6,4,7]⟩
  | .unramified =>
    ⟨[159,149,1,22,43,64,85,106,127,148],
     [95,21,85,42,106,63,127,84,148,105],
     [9,0,4,10,6,10,10,6,10,4],
     [12,0,8,6,10,5,5,10,6,8],
     [3,6,5,1,5,5,1,1,5,1]⟩
  | .ramified =>
    ⟨[93,17,109,32,124,47,139,62,154,77],
     [46,92,139,15,62,107,154,30,77,122],
     [7,0,4,10,6,10,10,6,10,4],
     [12,0,8,6,10,5,5,10,6,8],
     [3,6,1,11,0,5,1,6,8,5]⟩

theorem lift (br : Branch) : (data br).liftCheck 11 13 br := by
  cases br <;> decide +kernel

theorem residue (br : Branch) : (data br).residueCheck 11 13 br := by
  cases br <;> decide +kernel

#print axioms inverts
#print axioms scalar
#print axioms real
#print axioms layers
#print axioms lift
#print axioms residue

end Proofs.Beal.VariableReverse143Data
