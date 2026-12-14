module

public import Proofs.Beal.VariableR301DepthBranch
import Mathlib.Tactic

/-! # Six simultaneous divisions with a common depth -/

@[expose] public section
namespace Proofs.Beal.VariableR301DepthProfile
open NumberField VariableCover VariableCusp VariableRealFactor VariableLocalization
open VariableR301GlobalField VariableR301GlobalCurve VariableR301DepthChoice
open VariableR301Admissible (β)
open VariableOrbitUnits (E)
open VariableAmbient (T)
open scoped VariableAmbient VariableWitt
open VariableR301DepthBranch VariableR301GlobalPoint
open VariableDescent
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {M : Type} [Field M] [Finite M] [CharP M 43] (i : ZMod 43 →+* M)
    (solves : VariableSplitSamples.Solves 43 i)
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {7} ℚ B]
    [IsCMField B] {v : B} {hv : IsPrimitiveRoot v 7} {br : Branch}
    {P P₀ : Option (F B × F B)} {a b : ℤ} (global : Global hv 43 a b br P P₀)

include solves in
/-- All six local divisions use the same depth and the same global class.
At the place with seventh root four, every power of the signed generator is excluded. -/
theorem profile :
    ∃ A : ∀ u : I, ClassGroup (Cover 43 (curve i br u)),
      (∀ u, classMap 43 (base i u) (fe i hv br u) (W global) =
        A u ^ (43^(br.depth 43 a b) : ℕ)) ∧
      (∃ u, ∀ n : ℤ, character i br u (A u) ≠ (character i br u (gen i br u))^n) := by
  have at_each (u : I) :
      ∃ A : ClassGroup (Cover 43 (curve i br u)),
        classMap 43 (base i u) (fe i hv br u) (W global) = A ^ (43^(br.depth 43 a b) : ℕ) ∧
        (VariableSplitWitt.TestAt h br odd (hw u) →
          ∀ n : ℤ, character i br u A ≠ (character i br u (gen i br u))^n) := by
    obtain ⟨A,root,_,out⟩ := VariableSplitAssembly.division (E 301) h hv br odd (hw u)
      solves global
    exact ⟨A,root,out⟩
  choose A root out using at_each
  exact ⟨A,root,0,out 0 (first_test br)⟩

#print axioms profile

end
end Proofs.Beal.VariableR301DepthProfile
