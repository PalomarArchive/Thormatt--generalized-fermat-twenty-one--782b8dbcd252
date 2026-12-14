module

public import Proofs.Beal.VariableR301Real
import Mathlib.Tactic

/-! # A single real point pair for a primitive solution of signature (7,7,43) -/

@[expose] public section
namespace Proofs.Beal.VariableR301Points
open VariableSplitSevenClass VariableRealFactor VariableCusp
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

/-- The branch and both points are fixed before any choice of embedding. -/
theorem global {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1)
    (eq : a^7+b^7=c^43) :
    ∃ (br : Branch) (P P₀ : Option (F B × F B)), Global hz 43 a b br P P₀ := by
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp nz
  have real := VariableR301Real.branches prim eq hc
  exact choose_points hz hab (VariableSubstitution.points hz (by decide) real)

#print axioms global

end
end Proofs.Beal.VariableR301Points
