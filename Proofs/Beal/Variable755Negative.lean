module

public import Proofs.Beal.Variable755Constant
import Mathlib.Tactic

/-! # The negative diagonal at conductor 151 -/

@[expose] public section
namespace Proofs.Beal.Variable755Negative
open NumberField VariableRealFactor VariableUnits Variable755KernelData
open scoped Variable755Constant

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
variable {z : K} (hz : IsPrimitiveRoot z 151)
variable {a b : ℤ} {k : ZMod 5} {w : O K}

theorem negative
    (eq : quadratic hz a b = delta hz * (unitWord hz (comb k 0 0 0):O K) * w^5) :
    ∃ r < 5, ∃ y : O K, (151:O K)^(2*r)*quadratic hz a b = delta hz*y^5 := by
  obtain ⟨r,hr,v,hv⟩ := Variable755Constant.clear hz k
  refine ⟨r,hr,v*w,?_⟩
  rw [eq,mul_pow v,←hv]
  ring

#print axioms negative
end Proofs.Beal.Variable755Negative
