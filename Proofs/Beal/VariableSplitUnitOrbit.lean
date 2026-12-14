module

public import Proofs.Beal.VariableSplitUnitWord
import Mathlib.Tactic

/-! # Exact constants for both sides of the projected identity -/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitOrbit
open VariableR203OrbitUnits (E)
open VariableSplitUnitAction VariableSplitUnitReal
open VariableSplitUnitAnchor VariableSplitSymbolCoordinate VariableSplitSingleBoundary
open VariableSplitUnitAtoms VariableSplitUnitObstruction VariableSplitUnitTorsion
open VariableSplitUnitEdge VariableSplitUnitProject VariableSplitUnitWord
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
set_option maxHeartbeats 1500000

theorem one_line (F G : Plane) (i : S) :
    line (P F G) i = ∑ a : Rˣ, (a:R)^9 *
      (odd F i a * side G - odd G i a * side F) := by
  unfold line orbit
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,
    ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [P,side,one_mul,zero_mul]
  ring

theorem all_lines (F G : Plane) :
    line (P F G) 1 + line (P F G) 2 - line (P F G) 3 =
    total F * side G - side F * total G := by
  rw [one_line,one_line,one_line,←Finset.sum_add_distrib,←Finset.sum_sub_distrib,
    VariableSplitUnitWord.total,VariableSplitUnitWord.total,Finset.sum_mul,
    Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

variable {φ ψ : E → R} (h : Functional φ) (k : Functional ψ)

include h k in
theorem normalized (i : Index) :
    ∑ d : Δ, a (d,i) * raw φ ψ (rows.get i) d =
      (2:R)/56 * (((rows.get i).2.2.2:R) *
        triangle (mixed (P (real φ) (real ψ))) (rows.get i)) := by
  calc
    _ = ((rows.get i).2.2.2:R) / 56 *
        ∑ d : Δ, rate d * raw φ ψ (rows.get i) d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold a rate
      dsimp only
      ring
    _ = _ := by rw [full h k _ (valid_row i)]; ring

include h k in
theorem lhs :
    ∑ v : Δ × Index, a v * raw φ ψ (rows.get v.2) v.1 =
      2 * (total (real φ) * side (real ψ) - side (real φ) * total (real ψ)) := by
  rw [Fintype.sum_prod_type_right]
  simp only [normalized h k]
  rw [←Finset.mul_sum,certificate (parity h k),all_lines,←mul_assoc,
    div_mul_cancel₀ _ (by decide : (56:R) ≠ 0)]

#print axioms all_lines
#print axioms normalized
#print axioms lhs
end
end Proofs.Beal.VariableSplitUnitOrbit
