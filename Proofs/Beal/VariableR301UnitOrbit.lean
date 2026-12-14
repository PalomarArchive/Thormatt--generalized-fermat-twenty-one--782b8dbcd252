module

public import Proofs.Beal.VariableR301UnitWord
import Mathlib.Tactic

/-! # Exact constants for both sides of the projected identity -/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitOrbit
local notation "E" => VariableOrbitUnits.E 301
open VariableR301UnitAction VariableR301UnitReal
open VariableR301UnitAnchor VariableSplitSymbolCoordinate VariableR301CubicData
open VariableR301UnitAtoms VariableR301UnitObstruction VariableR301UnitTorsion
open VariableR301UnitEdge VariableR301UnitProject VariableR301UnitWord
noncomputable section
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
set_option maxHeartbeats 1500000

variable (m : ℕ)

theorem one_line (F G : Plane) (i : S) :
    line m (P F G) i = ∑ a : Rˣ, (a:R)^(42-m) *
      (odd F i a * side G - odd G i a * side F) := by
  unfold line orbit
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,
    ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [P,side,one_mul,zero_mul]
  ring

theorem all_lines (F G : Plane) :
    line m (P F G) 1 + 36*line m (P F G) 2 - 6*line m (P F G) 3 =
    total m F * side G - side F * total m G := by
  rw [one_line,one_line,one_line,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib,
    VariableR301UnitWord.total,VariableR301UnitWord.total,Finset.sum_mul,
    Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

variable {m} (hm : VariableR301Centered.Good m)
variable {φ ψ : E → R} (h : Functional φ) (k : Functional ψ)

include h k hm in
theorem normalized (i : Index m) :
    ∑ d : Δ, a m (d,i) * raw φ ψ ((rows m).get i) d =
      (2:R)/84 * ((((rows m).get i).2.2.2:R) *
        triangle (mixed m (P (real φ) (real ψ))) ((rows m).get i)) := by
  calc
    _ = (((rows m).get i).2.2.2:R) / 84 *
        ∑ d : Δ, rate m d * raw φ ψ ((rows m).get i) d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold a rate
      dsimp only
      ring
    _ = _ := by rw [full h k hm _ (valid_row hm i)]; ring

include h k hm in
theorem lhs :
    ∑ v : Δ × Index m, a m v * raw φ ψ ((rows m).get v.2) v.1 =
      2 * (total m (real φ) * side (real ψ) - side (real φ) * total m (real ψ)) := by
  rw [Fintype.sum_prod_type_right]
  simp only [normalized hm h k]
  rw [←Finset.mul_sum,certificate m hm (parity h k),all_lines,←mul_assoc,
    div_mul_cancel₀ _ (by decide : (84:R) ≠ 0)]

#print axioms all_lines
#print axioms normalized
#print axioms lhs
end
end Proofs.Beal.VariableR301UnitOrbit
