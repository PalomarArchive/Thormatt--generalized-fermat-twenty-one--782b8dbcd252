module

public import Proofs.Beal.VariableR301UnitTorsion
public import Proofs.Beal.VariableSplitUnitFixedRoot
import Mathlib.Tactic

/-! # Canonical radicals for paired arguments in conductor 301 -/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitFixedRoot
open VariableR301UnitAction VariableR301UnitObstruction
open VariableR301UnitTorsion (bar)
open VariableR301Admissible (ξ hξ)
open VariableR301Centered (Good)
open scoped VariableR301GlobalField
local notation "E" => VariableOrbitUnits.E 301
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

theorem bar_sq (x : E) : b bar (b bar x) = x := by
  rw [←AlgEquiv.mul_apply,←map_mul,show bar*bar = 1 by decide,map_one]
  rfl

theorem bar_inv : b bar ξ = ξ⁻¹ := by
  rw [b_ξ]
  apply eq_inv_of_mul_eq_one_left
  rw [←pow_succ,show bar.2.val.val + 1 = 43 by decide]
  exact hξ.pow_eq_one

theorem canonical {F : Type*} [Field F] [IsAlgClosed F]
    (i : E →+* F) (σ : F ≃+* F) (ext : ∀ x, σ (i x) = i (b bar x)) :
    ∃ s : E → F, (∀ x, (s x)^43 = i (x*b bar x)) ∧
      (∀ x y, s (x*y) = s x*s y) ∧ (∀ x, s (b bar x) = s x) ∧
      ∀ x y, y^43 = i (x*b bar x) → σ y = y → s x = y := by
  have inv : σ (i ξ) = (i ξ)⁻¹ := by rw [ext,bar_inv,map_inv₀]
  have prim := hξ.map_of_injective i.injective
  have fixed (x : E) : σ (i (x*b bar x)) = i (x*b bar x) := by
    rw [ext,map_mul (b bar),bar_sq,mul_comm]
  choose s hs using fun x => (VariableSplitUnitFixedRoot.fixed prim inv
    (by decide : Odd 43) (fixed x)).exists
  have eq (x : E) (y : F) (e : y^43 = i (x*b bar x)) (f : σ y = y) : s x = y :=
    VariableSplitUnitFixedRoot.unique prim inv (by decide) (hs x).2 f ((hs x).1.trans e.symm)
  refine ⟨s,fun x => (hs x).1,?_,?_,eq⟩
  · intro x y
    apply eq
    · rw [mul_pow,(hs x).1,(hs y).1,←map_mul,mul_mul_mul_comm,map_mul (b bar)]
    · rw [map_mul,(hs x).2,(hs y).2]
  · intro x
    exact eq _ _ (by rw [(hs x).1,bar_sq,mul_comm]) (hs x).2

#print axioms bar_inv
#print axioms canonical

end
end Proofs.Beal.VariableR301UnitFixedRoot
