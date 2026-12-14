module

public import Proofs.Beal.VariableR301Admissible
public import Proofs.Beal.VariableR301Invisible
public import Proofs.Beal.VariableOrbitReduction
public import Proofs.Beal.VariableSplitWeights
import Mathlib.Tactic

/-! # The zero weight, second weights and invisible classes on all three branches -/

@[expose] public section
namespace Proofs.Beal.VariableR301Weights
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitUnits VariableCover VariableLocalization VariableCusp
open VariableR301Admissible (β representative)
open VariableSplitTameCriterion (Admissible)
open VariableOrbitInvisible (Invisible LocallyTrivial)
open VariableR301Local (line)
open scoped VariableR301Local
local notation "K" => E 301

theorem primitive : IsPrimitiveRoot (3:ZMod 43) 42 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide)
  intro k hk hlt
  interval_cases k <;> decide

theorem weights : VariableSplitWeights.Tests 43 {7,9} := VariableSplitWeights.examples.2.1

variable {j σ : K ≃+* K} (hj : j (generator 301) = generator 301^216)
    (hs : σ (generator 301) = generator 301^218)
    (br : Branch) {x : PowerClasses 43 K}

include hs hj

theorem missing (adm : Admissible 43 (β br) j.toRingHom x)
    (wt : powerMap 43 σ.toRingHom x = x) : x = 1 := by
  obtain ⟨u,good,rfl⟩ := representative hj br adm
  exact VariableR301Detect.missing hj hs good (Or.inl rfl) (by rw [pow_one,wt])

theorem second (adm : Admissible 43 (β br) j.toRingHom x)
    {m : ℕ} (hm : m ∈ ({7,9} : Finset ℕ))
    (wt : powerMap 43 σ.toRingHom x = x^((3:ZMod 43)^(m-1)).val) : x = 1 := by
  obtain ⟨u,good,rfl⟩ := representative hj br adm
  refine VariableR301Detect.missing hj hs good ?_ wt
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl <;> decide

theorem kernel (adm : Admissible 43 (β br) j.toRingHom x) (inv : Invisible 43 x) :
    ∃ a b : ZMod 43, x = line 7 ^ a.val * line 9 ^ b.val := by
  obtain ⟨u,good,rfl⟩ := representative hj br adm
  exact VariableR301Invisible.kernel hj hs good inv

theorem local_kernel (adm : Admissible 43 (β br) j.toRingHom x) (loc : LocallyTrivial 43 x) :
    ∃ a b : ZMod 43, x = line 7 ^ a.val * line 9 ^ b.val :=
  kernel hj hs br adm (VariableOrbitReduction.invisible (by decide : 301=7*43) (by decide) loc)

#print axioms primitive
#print axioms missing
#print axioms second
#print axioms kernel
#print axioms local_kernel

end
end Proofs.Beal.VariableR301Weights
