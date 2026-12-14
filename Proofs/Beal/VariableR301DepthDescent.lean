module

public import Proofs.Beal.VariableR301DepthProfile
public import Proofs.Beal.VariableR301Points
public import Proofs.Beal.VariableR301Kernel
import Mathlib.Tactic

/-! # Reduction of signature (7,7,43) to the arithmetic obstructions at weights seven and nine -/

@[expose] public section
namespace Proofs.Beal.VariableR301DepthDescent
open NumberField VariableCover VariableCusp VariableRealFactor VariableLocalization
open VariableR301GlobalField VariableR301GlobalCurve VariableR301DepthChoice
open VariableR301Admissible (β)
open VariableOrbitUnits (E)
open VariableAmbient (T)
open scoped VariableAmbient VariableWitt
open VariableR301DepthBranch VariableR301GlobalPoint
open VariableDescent
open VariableR301DepthProfile (profile)
open VariableSplitTameArithmetic (Blocked)
open scoped VariableSplitSevenClass
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {M : Type} [Field M] [Finite M] [CharP M 43] (i : ZMod 43 →+* M)
    (solves : VariableSplitSamples.Solves 43 i)
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {7} ℚ B]
    [IsCMField B] {v : B} {hv : IsPrimitiveRoot v 7} {br : Branch}
    {P P₀ : Option (F B × F B)} {a b : ℤ} (global : Global hv 43 a b br P P₀)

/-- The only remaining tests are arithmetic. They involve no point of a cover. -/
abbrev Blocks (i : ZMod 43 →+* M) (br : Branch) : Prop :=
  ∀ m ∈ ({7,9} : Finset ℕ), Blocked (K := fun _ : I => T 43 M) 43 (β br)
    (base i) (VariableR301Centered.T m)

include solves global in
theorem contradiction (block : Blocks i br) : False := by
  obtain ⟨A,root,test⟩ := profile i solves global
  exact VariableSplitTameCriterion.excluded (K := fun _ : I => T 43 M)
    r hr (β br) (hb hv br) σ.toRingHom (W global) (br.depth 43 a b)
    cop 3 VariableR301Weights.primitive δ (sd hv br) δ_r VariableR301GlobalField.square
    (VariableR301Admissible.tame_fixed (σ := σ.toRingHom) hs br)
    (VariableR301GlobalPoint.fixed global)
    (curve i br) (ordinate i br) (base i) (fe i hv br) (loc i)
    (VariableR301DepthChoice.square i) (sq i br) (nz i br) (VariableR301DepthBranch.sign i hv br)
    (fun _ => (VariableR301WittPlaces.tame M).toRingHom) (tame_fixed i br) (compat i)
    A root (generator_nonzero i br) test {7,9} VariableR301Weights.weights VariableR301Centered.T
    (VariableR301Kernel.eig hs) (VariableR301Admissible.ne br) j.toRingHom ji
    (VariableR301Admissible.jb hj br)
    (fun _ => VariableR301Weights.missing hj hs br)
    (fun _ adm kill => VariableR301Kernel.local_kernel hj hs br adm (six i kill))
    block

include solves in
theorem integer_excluded (block : ∀ t, Blocks i t) {c : ℤ}
    (nonzero : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1)
    (eq : a^7+b^7=c^43) : False := by
  obtain ⟨t,_,_,points⟩ := VariableR301Points.global nonzero prim eq
  exact contradiction i solves points (block t)

/-- It suffices to supply the two obstructions on each of the three branches
over finite fields admitting the sample equations. -/
theorem excluded (block : ∀ (L : Type) [Field L] [Finite L] [CharP L 43] (u : ZMod 43 →+* L),
    VariableSplitSamples.Solves 43 u → ∀ t, Blocks u t) {c : ℤ}
    (nonzero : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1)
    (eq : a^7+b^7=c^43) : False := by
  apply VariableR301DepthChoice.choose
  intro L _ _ _ u sol
  exact integer_excluded u sol (block L u sol) nonzero prim eq

#print axioms contradiction
#print axioms integer_excluded
#print axioms excluded

end
end Proofs.Beal.VariableR301DepthDescent
