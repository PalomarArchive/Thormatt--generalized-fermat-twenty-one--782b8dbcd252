module

public import Proofs.Beal.VariableSplitSevenReal
import Mathlib.Tactic

/-! # Global points from a primitive integer solution of signature (7,7,29) -/

@[expose] public section
namespace Proofs.Beal.VariableSplitSevenPoints
open VariableSplitSevenClass VariableRealFactor VariableCusp
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

/-- Choose the branch and both points before making any local choices.
They are defined over the maximal real subfield of the seventh cyclotomic field. -/
theorem global {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1)
    (eq : a^7+b^7=c^29) :
    ∃ (br : Branch) (P P₀ : Option (F B × F B)), Global hz 29 a b br P P₀ := by
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp nz
  have h := VariableSplitSevenReal.branches prim eq hc
  exact choose_points hz hab (VariableSubstitution.points hz (by decide) h)

#print axioms global

end
end Proofs.Beal.VariableSplitSevenPoints
