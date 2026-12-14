module

public import Proofs.Beal.Variable755Slope
public import Proofs.Beal.Variable755SievePlaces
public import Proofs.Beal.Variable755Negative
import Mathlib.Tactic

/-! # Rational conductor twists at infinity -/

@[expose] public section
namespace Proofs.Beal.Variable755Infinity
open NumberField VariableUnits VariableRealFactor Variable755KernelData
open scoped Variable755Field
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
  [IsCyclotomicExtension {151} ℚ K] {z : K} (hz : IsPrimitiveRoot z 151)

theorem negative {a b : ℤ} (hab : IsCoprime a b)
    (m : Variable755Slope.Model hz a b (delta hz)) :
    ∃ r < 5, ∃ y : O K, (151:O K)^(2*r)*quadratic hz a b=delta hz*y^5 := by
  obtain ⟨k,i,j,t,w,eq⟩ := m
  obtain ⟨rfl,rfl,rfl⟩ := Variable755SievePlaces.negative hz hab eq
  exact Variable755Negative.negative hz eq

#print axioms negative
end
end Proofs.Beal.Variable755Infinity
