module

public import Proofs.Beal.VariableResidue

/-! # Tangent obstructions for p = 13, q = 11

Each branch has a separate lift and residue certificate. The common
soundness theorem passes these polynomial identities to every disk.
-/

@[expose] public section
namespace Proofs.Beal.Variable143Residue
open VariableResidue VariableCusp VariableWitt VariableWittDisk

set_option maxRecDepth 8000
set_option maxHeartbeats 950000

def data13 : Branch → Cert
  | .axis =>
    ⟨[66,11,44,0,44,71,5,6,61,88,11,88],
     [60,120,115,65,82,38,5,115,82,38,55,5],
     [8,0,8,10,9,8,5,5,8,9,10,8],
     [5,0,2,6,5,7,3,3,7,5,6,2],
     [8,5,4,7,5,6,10,6,10,0,9,1]⟩
  | .unramified =>
    ⟨[66,11,10,9,8,7,6,5,4,3,2,1],
     [61,1,116,2,117,3,118,4,119,5,120,6],
     [3,0,2,0,9,2,8,8,2,9,0,2],
     [5,0,2,6,5,7,3,3,7,5,6,2],
     [0,0,3,7,0,10,10,1,1,0,4,8]⟩
  | .ramified =>
    ⟨[66,11,32,53,74,95,116,16,37,58,79,100],
     [50,100,105,79,84,58,63,37,42,16,21,116],
     [1,0,2,0,9,2,8,8,2,9,0,2],
     [5,0,2,6,5,7,3,3,7,5,6,2],
     [2,4,1,3,2,6,8,7,9,2,1,3]⟩

theorem liftCheck13 (br : Branch) : (data13 br).liftCheck 13 11 br := by
  cases br <;> decide +kernel

theorem residueCheck13 (br : Branch) : (data13 br).residueCheck 13 11 br := by
  cases br <;> decide +kernel

scoped instance : Fact (Nat.Prime 13) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem test {F : Type*} [Field F] [Finite F]
    [CharP F 11] {w : F} {j : F →+* F} (hw : IsPrimitiveRoot w 13) (hneg : j w=w⁻¹)
    (br : Branch) (δ : K j) (hδ : (δ:F)=2-(w^11+(w^11)⁻¹)) :
    (disk (by decide : 11<13) ⟨5,rfl⟩ hw hneg br).Test
      (br.target 5 δ (π 11 j (origin (by decide : 11<13) ⟨5,rfl⟩ hw hneg br))) :=
  Cert.sound (by decide : 11<13) ⟨5,rfl⟩ hw hneg br δ hδ
    (liftCheck13 br) (residueCheck13 br)

#print axioms test

end Proofs.Beal.Variable143Residue
