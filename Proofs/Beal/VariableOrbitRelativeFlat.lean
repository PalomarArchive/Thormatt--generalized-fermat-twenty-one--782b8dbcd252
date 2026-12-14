module

public import Proofs.Beal.VariableOrbitEvenUnit
public import Proofs.Beal.VariableOrbitLocalKernel
public import Proofs.Beal.VariableOrbitInvisible
import Mathlib.Tactic

/-! # From an invisible unit class to a flat relative representative -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRelativeFlat
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitUnits VariableOrbitInvisible VariableOrbitLocalMap
open VariableOrbitLocalKernel (rel rel_class)
open VariableExclusion (powerClass Admissible)
open VariableDetection

variable {N q : ℕ} [NeZero N] [Fact q.Prime] [Fact (Odd q)]

theorem relative {j : E N ≃+* E N} {x : (E N)ˣ} (good : Admissible q j x)
    (inv : Invisible q (powerClass q x)) {u : U N}
    (hu : powerClass q x = powerClass q (asUnit (E N) u)) :
    ∃ v : U N, powerClass q x = relativeClass q j v ∧ Flat q (rel j v : O N) := by
  let v := u^((q+1)/2)
  have hv := VariableOrbitEvenUnit.relative_of_unit good u hu
  have h : powerClass q (asUnit (E N) (rel j v)) = powerClass q x ^ 1 := by
    rw [pow_one,hv,rel_class]
    rfl
  obtain ⟨t,ht⟩ := inv 1 (rel j v : O N) _ rfl h
  exact ⟨v,hv,flat_of_congruence ht⟩

#print axioms relative

end
end Proofs.Beal.VariableOrbitRelativeFlat
