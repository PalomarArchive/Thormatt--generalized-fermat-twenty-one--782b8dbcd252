module

public import Proofs.Beal.VariableConductorRoots
public import Proofs.Beal.VariableLocalRank
public import Proofs.Beal.VariableSeventeen
import Mathlib.Tactic

/-! # Conductor tests for (29,29,7)

The retained real matrix has rank 13, and the three odd layers have
rank 14. At the positive diagonal, the prescribed twist is 3 and the
three traces modulo 463 eliminate every slope.
-/

@[expose] public section
namespace Proofs.Beal.Variable203Examples
open VariableConductorMatrix
open VariableRamifiedSieve (Checks)
open VariableSeventeen (digits inverses matrix)
open VariableLocalRank (Layer packed)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

scoped instance : Fact (Nat.Prime 29) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩
scoped instance : Fact (Odd 7) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 463) := ⟨by decide⟩

def real29 : Certificate 29 7 where
  d := digits 6 2 15497194770166375265162
  inv := inverses 9670073546620094639
  dual := matrix 57494403278307577434801648453499672587902677755151961135839412353635913757625156218556952002055364255166317120918025910242521175269320712619088
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem layers29 (m : ℕ) (hm : Odd m) (bnd : m+2 ≤ 7) :
    Nonempty (Layer 29 7 m) := by
  have : m = 1 ∨ m = 3 ∨ m = 5 := by
    obtain ⟨i,hi⟩ := hm
    omega
  rcases this with rfl|rfl|rfl
  · apply packed 29 7 1 3042591246131969158594800 280432132851982744532
      518719851664147471174388557194842494086794265644647418949758168993715135792017162220113168630660584677004147191038777441490710520254563369382640424988628751282979066 <;> decide +kernel
  · apply packed 29 7 3 366741659678894650640000 280432132851982744532
      2443360544598821395049710237452532079649802107637561370507272425394455929510946804928862540926141544263023317045050987419429502185906295676521738197136487487953785144 <;> decide +kernel
  · apply packed 29 7 5 339153928861258396323200 280432132851982744532
      1359570633368808849250212914031392803477571996401842430343361987393393885485284074759423864292760691188365511552691883884691392953964110151370790771968929633262962867 <;> decide +kernel

theorem scale29 : (29:ZMod (7^2))^(2*3)*4^(7-1) = 1 := by decide +kernel

theorem checks29 : Checks 29 7 4 463 true ![13,28,87] := by decide +kernel

theorem sieve29 : VariableConductorRoots.Sieve 29 7 :=
  ⟨3,463,3,inferInstance,_,scale29,checks29⟩

#print axioms real29
#print axioms layers29
#print axioms scale29
#print axioms checks29
#print axioms sieve29

end
end Proofs.Beal.Variable203Examples
