module

public import Proofs.Beal.VariableR301Weights
public import Proofs.Beal.VariableR301Lines
import Mathlib.Tactic

/-! # The two explicit generators for all three branches -/

@[expose] public section
namespace Proofs.Beal.VariableR301Kernel
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitUnits VariableCover VariableLocalization VariableCusp
open VariableR301Admissible (β)
open VariableSplitTameCriterion (Admissible)
open VariableOrbitInvisible (Invisible LocallyTrivial)
open VariableR301Centered (T seven nine)
open scoped VariableR301Local
local notation "K" => E 301

variable {j σ : K ≃+* K} (hj : j (generator 301) = generator 301^216)
    (hs : σ (generator 301) = generator 301^218)
    (br : Branch) {x : PowerClasses 43 K}

include hs in
theorem eig (w : ℕ) (hw : w ∈ ({7,9}:Finset ℕ)) :
    powerMap 43 σ.toRingHom (T w) = T w ^ (3^w:ℕ) := by
  have hm : VariableR301Centered.Good w := by
    simpa only [Finset.mem_insert,Finset.mem_singleton,VariableR301Centered.Good] using hw
  rw [VariableR301Eigen.weight hm hs]
  apply pow_eq_pow_of_modEq _ (VariableKernel.classes_exponent _)
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [ZMod.natCast_zmod_val,Nat.cast_pow]
  rfl

include hj hs

theorem kernel (adm : Admissible 43 (β br) j.toRingHom x) (inv : Invisible 43 x) :
    ∃ a : ℕ → ℕ, x = ∏ w ∈ ({7,9}:Finset ℕ), T w ^ a w := by
  obtain ⟨v,w,e⟩ := VariableR301Weights.kernel hj hs br adm inv
  obtain ⟨c,hc⟩ := VariableR301Lines.identify seven
  obtain ⟨d,hd⟩ := VariableR301Lines.identify nine
  refine ⟨fun i => if i=7 then c.val*v.val else d.val*w.val,?_⟩
  rw [e,hc,hd,←pow_mul,←pow_mul,Finset.prod_insert (by decide),Finset.prod_singleton]
  rfl

theorem local_kernel (adm : Admissible 43 (β br) j.toRingHom x) (loc : LocallyTrivial 43 x) :
    ∃ a : ℕ → ℕ, x = ∏ w ∈ ({7,9}:Finset ℕ), T w ^ a w :=
  kernel hj hs br adm (VariableOrbitReduction.invisible (by decide : 301=7*43) (by decide) loc)

#print axioms eig
#print axioms kernel
#print axioms local_kernel

end
end Proofs.Beal.VariableR301Kernel
