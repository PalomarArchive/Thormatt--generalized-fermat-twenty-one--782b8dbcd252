module

public import Proofs.Beal.Variable755Projection
import Mathlib.Tactic

/-! # The nonconstant unit constraint at conductor 151

The four possible directions have total coefficient zero after the
coefficient at one is restored. Thus no nonzero multiple of the digit
of the conductor can lie in the image of the folded unit equations.
-/

@[expose] public section
namespace Proofs.Beal.Variable755KernelData
open VariableMatrix VariableUnits Variable755Kernel Variable755Projection

theorem folded (e : Word 151 5) (r : ZMod 5)
    (h : ∀ i, ∑ j, VariableMatrix.entry 5 c.d c.inv i j * e j =
      r * ((c.d (index i):ZMod 5) - c.d 1)) :
    r = 0 ∧ ∃ a b d t, e = comb a b d t := by
  obtain ⟨a,b,d,t,he,h₁⟩ := coordinates e r h
  refine ⟨?_,a,b,d,t,he⟩
  rw [row_one,he,projected_sum] at h₁
  linear_combination -h₁

#print axioms folded
end Proofs.Beal.Variable755KernelData
