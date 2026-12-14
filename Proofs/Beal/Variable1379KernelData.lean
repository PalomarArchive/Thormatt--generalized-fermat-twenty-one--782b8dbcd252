module

public import Proofs.Beal.Variable1379Projection
import Mathlib.Tactic

/-! # The nonconstant unit constraint at conductor 197

The three possible directions have total coefficient zero after the
coefficient at one is restored. Thus no nonzero multiple of the digit
of the conductor can lie in the image of the folded unit equations.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379KernelData
open VariableMatrix VariableUnits Variable1379Kernel Variable1379Projection

theorem folded (e : Word 197 7) (r : ZMod 7)
    (h : ∀ i, ∑ j, VariableMatrix.entry 7 c.d c.inv i j * e j =
      r * ((c.d (index i):ZMod 7) - c.d 1)) :
    r = 0 ∧ ∃ a b t, e = comb a b t := by
  obtain ⟨a,b,t,he,h₁⟩ := coordinates e r h
  refine ⟨?_,a,b,t,he⟩
  rw [row_one,he,projected_sum] at h₁
  linear_combination -h₁

#print axioms folded
end Proofs.Beal.Variable1379KernelData
