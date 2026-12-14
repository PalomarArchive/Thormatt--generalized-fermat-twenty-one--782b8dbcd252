module

public import Proofs.Beal.VariableSplitGlobalPoint
public import Proofs.Beal.VariableSplitGlobalDepth
import Mathlib.Tactic

/-! # Global division and signed candidates on the three concrete curves

The quotient of the two point classes is fixed under the tame action.
Every division point therefore has a signed value to which the global
weight and virtuality tests apply. A trivial signed value gives one
more division over the nonsplit field.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitGlobalCandidate
open NumberField VariableCover VariableRealFactor VariableCusp
open VariableSplitGlobalField VariableSplitGlobalCurve VariableSplitGlobalPoint
open VariableSplitGlobalVirtual (Candidate)
open VariableSplitUnitBranches (β)
open VariableSplitDefectSign (beta_s beta_j)
noncomputable section
set_option maxHeartbeats 1150000
set_option maxRecDepth 7100

variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {7} ℚ B]
    [IsCMField B] {v : B} {hv : IsPrimitiveRoot v 7} {br : Branch}
    {P P₀ : Option (F B × F B)} {a b : ℤ}
    (global : Global hv 29 a b br P P₀)

local notation "G" => ClassGroup (Cover 29 (d hv br))
local notation "χ" => charAt hv br
local notation "λ₀" => diff hv br

theorem candidate (n : ℕ) (Q : G) (eq : λ₀^[n] Q = W global) :
    Candidate σ n (χ Q) :=
  VariableSplitGlobalDepth.candidate r hr (β br) (hb hv br) (ne br) (good br)
    δ (sd hv br) δ_r σ hs square (beta_s br) j hj ji (beta_j br) n Q
    (fixed_of_division global n Q eq)

theorem divide (Q : G) (tr : χ Q = 1) : ∃ R : G, λ₀ R = Q :=
  VariableKernel.divide r hr (β br) (hb hv br) cop Q tr

theorem advance (n : ℕ) (Q : G) (eq : λ₀^[n] Q = W global) (tr : χ Q = 1) :
    ∃ R : G, λ₀^[n+1] R = W global := by
  obtain ⟨R,h⟩ := divide Q tr
  exact ⟨R,by rw [Function.iterate_succ_apply,h,eq]⟩

theorem terminal (m : ℕ) (Q : G) (eq : λ₀^[28*m] Q = W global) : χ Q = 1 :=
  VariableSplitGlobalCompare.endpoint (candidate global _ Q eq) m rfl

theorem exclude (m : ℕ)
    (inside : ∀ (n : ℕ) (Q : G), n < 28*m → λ₀^[n] Q = W global → χ Q ≠ 1 → False)
    (last : ∀ Q : G, λ₀^[28*m] Q = W global → χ Q = 1 → False) : False := by
  have all (n : ℕ) (le : n ≤ 28*m) : ∃ Q : G, λ₀^[n] Q = W global := by
    induction n with
    | zero => exact ⟨W global,rfl⟩
    | succ n ih =>
      obtain ⟨Q,e⟩ := ih (by omega)
      exact advance global n Q e (Classical.byContradiction fun nz => inside n Q le e nz)
  obtain ⟨Q,e⟩ := all (28*m) le_rfl
  exact last Q e (terminal global m Q e)

#print axioms candidate
#print axioms advance
#print axioms terminal
#print axioms exclude
end
end Proofs.Beal.VariableSplitGlobalCandidate
