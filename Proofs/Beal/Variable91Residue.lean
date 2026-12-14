module

public import Proofs.Beal.VariableResidue

/-! # Tangent obstructions for p = 13, q = 7

Each branch has a separate lift and residue certificate. The common
soundness theorem passes these polynomial identities to every disk.
-/

@[expose] public section
namespace Proofs.Beal.Variable91Residue
open VariableResidue VariableCusp VariableWitt VariableWittDisk

set_option maxRecDepth 8000
set_option maxHeartbeats 950000

def data13 : Branch → Cert
  | .axis =>
    ⟨[7,14,0,10,31,7,7,7,7,32,4,14],
     [42,35,17,42,42,39,35,0,45,42,42,18],
     [3,0,4,6,1,5,4,4,5,1,6,4],
     [3,0,0,3,2,4,2,2,4,2,3,0],
     [2,4,0,4,2,4,0,4,0,2,0,4]⟩
  | .unramified =>
    ⟨[23,46,24,2,29,7,34,12,39,17,44,22],
     [1,2,7,12,17,22,27,24,29,34,39,44],
     [5,0,0,4,4,5,5,5,5,4,4,0],
     [3,0,0,3,2,4,2,2,4,2,3,0],
     [5,3,2,3,0,2,4,6,1,3,0,1]⟩
  | .ramified =>
    ⟨[17,34,22,10,47,35,23,11,48,36,24,12],
     [5,10,35,11,36,12,37,22,47,23,48,24],
     [6,0,0,4,4,5,5,5,5,4,4,0],
     [3,0,0,3,2,4,2,2,4,2,3,0],
     [0,0,3,5,6,5,0,0,2,1,2,4]⟩

theorem liftCheck13 (br : Branch) : (data13 br).liftCheck 13 7 br := by
  cases br <;> decide +kernel

theorem residueCheck13 (br : Branch) : (data13 br).residueCheck 13 7 br := by
  cases br <;> decide +kernel

scoped instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem test {F : Type*} [Field F] [Finite F]
    [CharP F 7] {w : F} {j : F →+* F} (hw : IsPrimitiveRoot w 13) (hneg : j w=w⁻¹)
    (br : Branch) (δ : K j) (hδ : (δ:F)=2-(w^7+(w^7)⁻¹)) :
    (disk (by decide : 7<13) ⟨3,rfl⟩ hw hneg br).Test
      (br.target 3 δ (π 7 j (origin (by decide : 7<13) ⟨3,rfl⟩ hw hneg br))) :=
  Cert.sound (by decide : 7<13) ⟨3,rfl⟩ hw hneg br δ hδ
    (liftCheck13 br) (residueCheck13 br)

#print axioms test

end Proofs.Beal.Variable91Residue
