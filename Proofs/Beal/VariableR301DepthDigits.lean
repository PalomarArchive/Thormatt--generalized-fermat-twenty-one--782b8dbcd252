module

public import Proofs.Beal.VariableR301GlobalField
public import Proofs.Beal.VariableSplitResidue
public import Proofs.Beal.VariableSplitAssembly
import Mathlib.Tactic

/-! # All six shifts and one terminal digit on each branch at 43 -/

@[expose] public section
namespace Proofs.Beal.VariableR301DepthDigits
open VariableCusp VariableWitt VariableCharacter VariableSplitWitt VariableSplitSamples
open VariableResidue VariableR301GlobalField
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

/-- For each branch the last list is a reciprocal of the shift modulo
the seventh cyclotomic polynomial. The two lifts agree since 43 ≡ 1 mod 7. -/
def data : Branch → VariableAwayResidue.Cert
  | .axis =>
    ⟨[365,730,1096,322,408,1483],
     [365,730,1096,322,408,1483],
     [16,0,27,32,32,27],
     [25,0,12,18,18,12],
     [4,0,3,20,20,3]⟩
  | .unramified =>
    ⟨[243,486,19,1401,934,467],
     [243,486,19,1401,934,467],
     [25,0,20,23,23,20],
     [25,0,12,18,18,12],
     [8,0,4,35,35,4]⟩
  | .ramified =>
    ⟨[1819,1789,1801,1813,1825,1837],
     [1819,1789,1801,1813,1825,1837],
     [9,0,20,23,23,20],
     [25,0,12,18,18,12],
     [12,0,22,40,40,22]⟩

theorem lift (br : Branch) : (data br).liftCheck 7 43 br := by
  cases br <;> decide +kernel

theorem reciprocal (br : Branch) : VariableSplitResidue.shiftCheck (data br) 7 43 := by
  cases br <;> decide +kernel

theorem shifts (br : Branch) {M : Type*} [Field M] [Finite M] [CharP M 43]
    {w : M} (hw : IsPrimitiveRoot w 7) : Shift h br odd hw :=
  VariableSplitResidue.shift_sound h odd hw (lift br) (reciprocal br)

theorem four : IsPrimitiveRoot (4:ZMod 43) 7 :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))

def moment (br : Branch) : ZMod 43 :=
  let w : ZMod 43 := 4
  let g := ev w (data br).G
  transport g (br.target 21 (2-(w^43+(w^43)⁻¹)) (-g^2)) 0

theorem moments : moment .axis=11 ∧ moment .unramified=35 ∧ moment .ramified=27 := by
  decide +kernel

private theorem test {a E : ZMod 43} {v : ℕ → ZMod 43}
    (hs : shift 43 E ≠ 0) (hm : transport a v 0 ≠ 0) : Test 43 a E v := by
  rw [Test,resultant,ZMod.pow_card,ZMod.pow_card_sub_one_eq_one hs,mul_one,add_sub_cancel_right]
  exact mul_ne_zero hs hm

theorem terminal (br : Branch) : TestAt h br odd four := by
  apply test (shifts br four)
  have eq := (VariableSplitResidue.residues h odd four (lift br)).1
  have k := (disk h br odd four).residue
  rw [k,eq]
  change moment br ≠ 0
  cases br <;> simp only [moments.1,moments.2.1,moments.2.2] <;> decide

#print axioms lift
#print axioms shifts
#print axioms moments
#print axioms terminal

end
end Proofs.Beal.VariableR301DepthDigits
