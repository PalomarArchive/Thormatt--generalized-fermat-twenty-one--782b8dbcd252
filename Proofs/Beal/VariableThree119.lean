module

public import Proofs.Beal.VariableThreeCriterion
public import Proofs.Beal.Variable119ClassNumber
public import Proofs.Beal.VariableSeventeen
import all Proofs.Beal.VariableLocalRank

/-! # The prime coefficient equation a^17 + b^17 = 3 c^7

Each value of the ramification flag gives a different infinity disk.
The same 17th-root exponent and conductor-119 class calculation serve
both disks. The place at 3 is controlled by the 24th power of Frobenius.
-/

@[expose] public section
namespace Proofs.Beal.VariableThree119
open VariableThreeSupport

set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
scoped instance : Fact (Odd 7) := ⟨by decide⟩

def data : Bool → VariableThreeResidue.Cert
  | false => ⟨[23,46,7,17,27,37,47,8,18,28,38,48,9,19,29,39],
      [14,28,29,30,8,9,10,37,38,39,40,18,19,20,47,48],
      [1,0,0,3,2,0,6,2,6,6,2,6,0,2,3,0]⟩
  | true => ⟨[29,9,28,47,17,36,6,25,44,14,33,3,22,41,11,30],
      [7,14,11,8,25,22,19,36,33,30,27,44,41,38,6,3],
      [2,0,0,3,2,0,6,2,6,6,2,6,0,2,3,0]⟩

theorem lifts (e : Bool) : (data e).liftCheck 17 7 e := by cases e <;> decide +kernel

theorem tests (e : Bool) : (data e).check 17 7 := by cases e <;> decide +kernel

theorem layers (m : ℕ) (hm : Odd m) (bnd : m+2 ≤ 7) :
    Nonempty (VariableLocalRank.Layer 17 7 m) :=
  VariableLocalRank.seventeen_layers m hm bnd

noncomputable def certificate : VariableThreeCriterion.Certificate 17 7 where
  range := ⟨by decide,by decide⟩
  hp3 := by decide
  hq3 := by decide
  support := VariableThreeSupport.three
  inverts := ⟨8,by decide,by decide⟩
  coprime := by decide
  slope he := VariableThreeSlope.seventeen he
  real := .of_lt (by decide) VariableSeventeen.cert17_7
  layers := layers
  data := data
  lift := lifts
  residue := tests

theorem integer_excluded {a b c : ℤ} (hc : c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^17+b^17 ≠ 3*c^7 :=
  certificate.excluded Variable119ClassNumber.class_number_sevens hc prim

#print axioms lifts
#print axioms tests
#print axioms layers
#print axioms integer_excluded
end Proofs.Beal.VariableThree119
