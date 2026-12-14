module

public import Proofs.Beal.VariableR203Invisible
public import Proofs.Beal.VariableR203JacobiClass
public import Proofs.Beal.VariableR203JacobiEigen
import Mathlib.Tactic

/-! # Missing weights at conductor 203

The exact order of the class group at 29, its generator and the
local Jacobi test are discharged here. Only one even weight may
occur. Every class invisible modulo 29 is a relative unit.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203Weights
open NumberField VariableR203OrbitUnits VariableR203Jacobi
open VariableDetection VariableLocalization VariableR203Invisible
open VariableExclusion (powerClass Admissible)
open VariableR203JacobiClass (nonprincipal local_nonunit)
open VariableR203JacobiVirtual (ideal_power)
noncomputable section
set_option maxHeartbeats 1200000
variable {j σ : E ≃+* E} {x : Eˣ} {b : ℕ}

theorem absent (hj : j generator = generator^146)
    (hs : σ generator = generator^176)
    (good : Admissible 29 j x)
    (wt : powerMap 29 σ.toRingHom (powerClass 29 x) = powerClass 29 x ^ b)
    (even : b^14 ≡ 1 [MOD 29]) (distinct : ¬ 9 ≡ b [MOD 29]) :
    powerClass 29 x = 1 := by
  obtain ⟨I,base⟩ := ideal_power
  exact VariableR203Detect.absent hj hs base (nonprincipal base)
    (VariableR203JacobiEigen.eigen σ hs) good wt even distinct

theorem missing (hj : j generator = generator^146)
    (hs : σ generator = generator^176)
    (good : Admissible 29 j x) (w : b = 1 ∨ b = 22 ∨ b = 13)
    (wt : powerMap 29 σ.toRingHom (powerClass 29 x) = powerClass 29 x ^ b) :
    powerClass 29 x = 1 := by
  apply absent hj hs good wt <;> rcases w with rfl|rfl|rfl <;> decide

theorem unit (good : Admissible 29 j x) (inv : Invisible (powerClass 29 x)) :
    ∃ v : U, powerClass 29 x = relativeClass 29 j v ∧
      VariableR203LocalMap.Flat (relUnit j v : O) := by
  obtain ⟨I,base⟩ := ideal_power
  obtain ⟨v,hv⟩ := as_unit base (nonprincipal base) local_nonunit good inv
  exact relative_flat good inv hv

#print axioms absent
#print axioms missing
#print axioms unit
end
end Proofs.Beal.VariableR203Weights
