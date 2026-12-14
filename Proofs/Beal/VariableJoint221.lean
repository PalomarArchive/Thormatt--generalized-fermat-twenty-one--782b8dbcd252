module

public import Proofs.Beal.VariableJointCriterion
public import Proofs.Beal.VariableSeventeen
import Mathlib.Tactic

/-! # Conditional reduction of (17,17,13) at four places

The two orders used below are both four. Modulo 17 this gives inversion
at the second Frobenius power, with four orbits of primitive roots.
Modulo 16 it gives the threshold for the class number of conductor 221.
The local and real-field tests are unconditional. The class-number
bound remains a hypothesis of the signed exclusion.

Regenerate the local data with
`uv run attempts/beal/multiplace/survey.py 17 13`.
-/

@[expose] public section
namespace Proofs.Beal.VariableJoint221
open NumberField VariableCusp VariableJointCriterion VariableLocalRank VariableResidue

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

scoped instance : Fact (Nat.Prime 17) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 13) := ⟨by decide⟩
scoped instance : Fact (Odd 13) := ⟨by decide⟩

theorem order_mod_seventeen : orderOf ((13 : ℕ) : ZMod 17) = 4 :=
  (orderOf_eq_iff (by decide : 0 < 4)).mpr (by decide)

theorem order_mod_sixteen : orderOf ((13 : ℕ) : ZMod 16) = 4 :=
  (orderOf_eq_iff (by decide : 0 < 4)).mpr (by decide)

theorem outside_old_criterion : IsEmpty (VariableCriterion.Certificate 17 13) :=
  ⟨fun c => (by decide : (4 : ℕ) ≠ 17-1) (order_mod_seventeen.symm.trans c.order)⟩

theorem inverts : Inverts 17 13 :=
  inverts_of_even (by decide) (by rw [order_mod_seventeen]; decide)

theorem layers (m : ℕ) (hm : Odd m) (bnd : m+2 ≤ 13) :
    Nonempty (Layer 17 13 m) := by
  have : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 := by
    obtain ⟨k,h⟩ := hm
    omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl
  · apply packed 17 13 1 4685311888569066391 6280677915
      7537087818064408438146534982409320084466236222219138604684939460624325 <;> decide +kernel
  · apply packed 17 13 3 4020163798516500882 6280677915
      55523465139989405250127327161981131897557341174851223092457394882034834 <;> decide +kernel
  · apply packed 17 13 5 6004676225424795750 6280677915
      54606823817932040867497574476104195247729298575409619116723479488896167 <;> decide +kernel
  · apply packed 17 13 7 1374149302241314625 6280677915
      118996994652452920020076038641002199859602025869849100387258312805755676 <;> decide +kernel
  · apply packed 17 13 9 6666180538673828250 6280677915
      176996155999550962369506096294742991029241117369913218254913450379949114 <;> decide +kernel
  · apply packed 17 13 11 3358663069578602838 6280677915
      63921311354696322797855800952596472603641343781354411085032387844023024 <;> decide +kernel

def data : Branch → Cert
  | .axis =>
    ⟨[130,91,13,91,26,78,124,46,130,130,45,136,13,65,0,78],
     [65,130,65,117,104,26,150,71,13,117,59,149,104,26,13,65],
     [12,0,0,0,4,12,7,4,6,6,4,7,12,4,0,0],
     [0,0,4,12,11,11,1,8,6,6,8,1,11,11,12,4],
     [1,2,12,4,10,1,11,4,12,3,11,4,1,5,11,3]⟩
  | .unramified =>
    ⟨[146,123,81,39,166,124,82,40,167,125,83,41,168,126,84,42],
     [20,40,41,42,43,82,83,84,85,124,125,126,127,166,167,168],
     [8,0,4,0,3,0,5,0,2,2,0,5,0,3,0,4],
     [0,0,4,12,11,11,1,8,6,6,8,1,11,11,12,4],
     [0,0,6,0,4,5,10,1,0,0,12,3,8,9,0,7]⟩
  | .ramified =>
    ⟨[59,118,20,91,162,64,135,37,108,10,81,152,54,125,27,98],
     [103,37,152,98,44,135,81,27,142,64,10,125,71,162,108,54],
     [7,0,4,0,3,0,5,0,2,2,0,5,0,3,0,4],
     [0,0,4,12,11,11,1,8,6,6,8,1,11,11,12,4],
     [3,6,11,0,8,12,6,5,5,1,1,0,7,11,6,8]⟩

theorem lift (br : Branch) : (data br).liftCheck 17 13 br := by
  cases br <;> decide +kernel

theorem residue (br : Branch) : (data br).residueCheck 17 13 br := by
  cases br <;> decide +kernel

def certificate : Certificate 17 13 where
  lt := by decide
  scalar := VariableSeventeen.scalar17_13
  real := VariableSeventeen.cert17_13
  layers := layers
  data := data
  lift := lift
  residue := residue

/-- The only remaining input is the class-number bound for conductor 221. -/
theorem integer_excluded_of_bound
    (classes : ¬ 13^4 ∣ classNumber (CyclotomicField (17*13) ℚ))
    {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^17 + b^17 ≠ c^13 := by
  let E := CyclotomicField (17*13) ℚ
  let _ : IsCyclotomicExtension {17*13} ℚ E := CyclotomicField.isCyclotomicExtension (17*13) ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField E (S := {17*13}) ⟨17*13,rfl,by decide⟩
  have threshold : ¬ 13^orderOf ((13 : ℕ) : ZMod (2^(3+1))) ∣ classNumber E := by
    rw [show 2^(3+1) = (16 : ℕ) by decide,order_mod_sixteen]
    exact classes
  exact certificate.excluded_of_minus inverts E (B := SeventeenTraceField.C17)
    (VariableValuation.no_inverted E certificate.lt (by decide : 2^(3+1) ∣ 17-1) threshold)
    (VariableSeventeen.norm_classes 13) nz prim

#print axioms order_mod_seventeen
#print axioms order_mod_sixteen
#print axioms outside_old_criterion
#print axioms layers
#print axioms lift
#print axioms residue
#print axioms certificate
#print axioms integer_excluded_of_bound

end Proofs.Beal.VariableJoint221
