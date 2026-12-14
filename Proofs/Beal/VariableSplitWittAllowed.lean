module

public import Proofs.Beal.VariableSplitWittGenerator
public import Proofs.Beal.VariableSplitWittInvisible
public import Proofs.Beal.VariableSplitGlobalKernel
import Mathlib.Tactic

/-! # From the two allowed tame weights to the global congruence -/

@[expose] public section
namespace Proofs.Beal.VariableSplitWittAllowed
open Polynomial NumberField VariableR203OrbitUnits VariableR203Kernel VariableSplitUnitAction
open VariableAmbient (T Z)
open scoped VariableAmbient VariableWitt
open VariableCover VariableLocalization VariableSplitGlobalCompare VariableSplitGlobalVirtual
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open VariableSplitGlobalField
variable {M : Type*} [Field M] [Finite M] [CharP M 29] (i : F →+* M)

variable {u : E ≃+* E} {n : ℕ} {c : PowerClasses 29 E}

def AtAll (i : F →+* M) (u : E ≃+* E) (c : PowerClasses 29 E) : Prop :=
  ∀ {w : F} (hw : IsPrimitiveRoot w 7), Allowed u c
    (VariableAwayAssembly.f E h (hw.map_of_injective i.injective))

theorem invisible (hc : Candidate u n c) (all : AtAll i u c) :
    VariableR203Invisible.Invisible c := by
  apply VariableSplitWittInvisible.invisible (L:=M)
  intro a ha hb
  exact ⟨_,VariableSplitWittGenerator.image i a ha hb,
    local_zero hc _ (all (VariableSplitWittGenerator.all_roots a ha hb))⟩

#print axioms invisible

end
end Proofs.Beal.VariableSplitWittAllowed
