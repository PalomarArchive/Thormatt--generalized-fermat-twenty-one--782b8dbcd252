module

public import Proofs.Beal.VariableSplitWittAllowed
import Mathlib.Tactic

/-! # The only possible exceptional character has nineteen steps left -/

@[expose] public section
namespace Proofs.Beal.VariableSplitWittKernel
open Polynomial NumberField VariableR203OrbitUnits VariableR203Kernel VariableSplitUnitAction
open VariableAmbient (T Z)
open scoped VariableAmbient VariableWitt
open VariableCover VariableLocalization VariableSplitGlobalVirtual VariableSplitGlobalKernel VariableSplitWittAllowed VariableSplitCentered
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open VariableSplitGlobalField
variable {M : Type*} [Field M] [Finite M] [CharP M 29] (i : F →+* M)

variable {u : E ≃+* E} {n : ℕ} {c : PowerClasses 29 E}
    (hc : Candidate u n c) (all : AtAll i u c)
include hc all

theorem exceptional : OnLine c := of_invisible hc (invisible i hc all)

theorem restrict (L : Type) [Field L] [Algebra E L]
    [IsSplittingField E L (VariableSplitKummer.radical 29 (centered hz hξ : O))]
    {m : ℕ} (lt : n < 28*m) (nz : c ≠ 1) :
    n % 28 = 9 ∧ n+19 ≤ 28*m ∧ powerMap 29 (algebraMap E L) c = 1 := by
  have e := exceptional i hc all
  exact ⟨depth hc e nz,gap hc e nz lt,dies L e⟩

#print axioms exceptional
#print axioms restrict

end
end Proofs.Beal.VariableSplitWittKernel
