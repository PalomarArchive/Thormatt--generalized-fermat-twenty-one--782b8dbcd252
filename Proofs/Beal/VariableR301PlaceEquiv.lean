module

public import Proofs.Beal.VariableR301PlaceImage
import Mathlib.Tactic

/-! # Comparison of the chosen completion with the Witt cyclotomic field -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceEquiv
open VariableR301PlacePrime VariableR301PlaceTame
open VariableR301PlacePadic VariableR301PlaceScalar VariableR301PlaceUniformizer
open VariableAmbient hiding incl
open VariableWitt hiding K
open Polynomial
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
open scoped VariableR301GlobalField VariableOrbitUnits
local notation "E" => VariableOrbitUnits.E 301
local notation "O" => VariableOrbitUnits.O 301
local notation "gen" => VariableOrbitUnits.gen 301
local instance : CharZero K := charZero_of_injective_ringHom ι.injective

/-- Lift the scalar embedding, matching the chosen primitive 43rd roots. -/
def down : T 43 F →+* K := AdjoinRoot.lift scalar χ (by
  rw [eval₂_eq_eval_map,map_cyclotomic]
  exact prim.isRoot_cyclotomic (by decide))

theorem down_of (x : U 43 F) : down (AdjoinRoot.of (phi 43 F) x) = scalar x :=
  AdjoinRoot.lift_of _

theorem down_incl (x : W 43 F) : down (VariableAmbient.incl 43 F x) = base x :=
  down_of _

theorem down_ξ : down (ξ 43 F) = χ := AdjoinRoot.lift_root _

theorem down_Z : down (Z 43 (4:F)) = w := (down_incl _).trans base_Z

theorem surjective : Function.Surjective down := by
  intro x
  apply RingHom.mem_fieldRange.mp
  refine VariableR301PlaceImage.whole down.fieldRange ?_ ⟨_,down_ξ⟩ x
  intro a
  refine ⟨AdjoinRoot.of (phi 43 F) (coeff.symm a),?_⟩
  rw [down_of]
  exact congrArg j (coeff.apply_symm_apply a)

/-- Ring equivalence with the primitive roots fixed by the chosen place. -/
def equiv : K ≃+* T 43 F := (RingEquiv.ofBijective down ⟨down.injective,surjective⟩).symm

theorem equiv_down (y : T 43 F) : equiv (down y) = y := equiv.apply_symm_apply y
theorem down_equiv (x : K) : down (equiv x) = x := equiv.symm_apply_apply x

theorem equiv_χ : equiv χ = ξ 43 F := by rw [←down_ξ,equiv_down]
theorem equiv_w : equiv w = Z 43 (4:F) := by rw [←down_Z,equiv_down]

theorem equiv_scalar (x : U 43 F) : equiv (scalar x) = AdjoinRoot.of (phi 43 F) x := by
  rw [←down_of,equiv_down]

theorem equiv_base (x : W 43 F) : equiv (base x) = VariableAmbient.incl 43 F x := by
  rw [←down_incl,equiv_down]

theorem symm_residue (x : W 43 F) :
    Rep (equiv.symm (VariableAmbient.incl 43 F x)) (ρ 43 F x) := by
  rw [←equiv_base,equiv.symm_apply_apply]
  exact base_residue _

theorem symm_integral (x : W 43 F) :
    V (equiv.symm (VariableAmbient.incl 43 F x)) ≤ 1 := (symm_residue x).int

/-- Transport the normalized valuation to the Witt model. -/
def valuation : Valuation (T 43 F) (WithZero (Multiplicative ℤ)) :=
  V.comap equiv.symm.toRingHom

theorem equiv_isometry (x : K) : valuation (equiv x) = V x := by
  change V (equiv.symm (equiv x)) = _
  rw [equiv.symm_apply_apply]

theorem value_43 : valuation 43 = WithZero.exp (-42 : ℤ) := by
  rw [←show equiv 43 = 43 from map_ofNat _ _,equiv_isometry,v_43]

#print axioms value_43
#print axioms symm_integral
#print axioms surjective
#print axioms equiv_w
#print axioms equiv_χ
#print axioms equiv_scalar

end
end Proofs.Beal.VariableR301PlaceEquiv
