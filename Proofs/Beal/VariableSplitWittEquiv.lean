module

public import Proofs.Beal.VariableSplitWittImage
import Mathlib.Tactic

/-! # Comparison of the chosen completion with the Witt cyclotomic field -/

@[expose] public section
namespace Proofs.Beal.VariableSplitWittEquiv
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceTame
open VariableSplitWittPadic VariableSplitWittScalar VariableSplitPlaceUniformizer
open VariableAmbient hiding incl
open VariableWitt hiding K
open Polynomial
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : CharZero K := charZero_of_injective_ringHom ι.injective

/-- Lift the scalar embedding, matching the chosen primitive 29th roots. -/
def down : T 29 F →+* K := AdjoinRoot.lift scalar χ (by
  rw [eval₂_eq_eval_map,map_cyclotomic]
  exact prim.isRoot_cyclotomic (by decide))

theorem down_of (x : U 29 F) : down (AdjoinRoot.of (phi 29 F) x) = scalar x :=
  AdjoinRoot.lift_of _

theorem down_incl (x : W 29 F) : down (VariableAmbient.incl 29 F x) = base x :=
  down_of _

theorem down_ξ : down (ξ 29 F) = χ := AdjoinRoot.lift_root _

theorem down_Z : down (Z 29 (7:F)) = w := (down_incl _).trans base_Z

theorem surjective : Function.Surjective down := by
  intro x
  apply RingHom.mem_fieldRange.mp
  refine VariableSplitWittImage.whole down.fieldRange ?_ ⟨_,down_ξ⟩ x
  intro a
  refine ⟨AdjoinRoot.of (phi 29 F) (coeff.symm a),?_⟩
  rw [down_of]
  exact congrArg j (coeff.apply_symm_apply a)

/-- Ring equivalence with the primitive roots fixed by the chosen place. -/
def equiv : K ≃+* T 29 F := (RingEquiv.ofBijective down ⟨down.injective,surjective⟩).symm

theorem equiv_down (y : T 29 F) : equiv (down y) = y := equiv.apply_symm_apply y
theorem down_equiv (x : K) : down (equiv x) = x := equiv.symm_apply_apply x

theorem equiv_χ : equiv χ = ξ 29 F := by rw [←down_ξ,equiv_down]
theorem equiv_w : equiv w = Z 29 (7:F) := by rw [←down_Z,equiv_down]

theorem equiv_scalar (x : U 29 F) : equiv (scalar x) = AdjoinRoot.of (phi 29 F) x := by
  rw [←down_of,equiv_down]

theorem equiv_base (x : W 29 F) : equiv (base x) = VariableAmbient.incl 29 F x := by
  rw [←down_incl,equiv_down]

theorem symm_residue (x : W 29 F) :
    Rep (equiv.symm (VariableAmbient.incl 29 F x)) (ρ 29 F x) := by
  rw [←equiv_base,equiv.symm_apply_apply]
  exact base_residue _

theorem symm_integral (x : W 29 F) :
    V (equiv.symm (VariableAmbient.incl 29 F x)) ≤ 1 := (symm_residue x).int

#print axioms symm_integral
#print axioms surjective
#print axioms equiv_w
#print axioms equiv_χ
#print axioms equiv_scalar

end
end Proofs.Beal.VariableSplitWittEquiv
