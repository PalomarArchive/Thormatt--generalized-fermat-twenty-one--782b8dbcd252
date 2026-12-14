module

public import Proofs.Beal.VariableSplitWittKernel
public import Proofs.Beal.VariableSplitGlobalCurve
import Mathlib.Tactic

/-! # Choosing the two auxiliary extensions at conductor 203 -/

@[expose] public section
namespace Proofs.Beal.VariableSplitDepthChoice
open Polynomial NumberField
open VariableR203OrbitUnits (E O)
open VariableR203Kernel (hz hξ)
open VariableSplitUnitAction (ξ)
open VariableSplitCentered (centered)
open VariableCover VariableLocalization VariableRealFactor VariableCusp
open VariableAmbient (T Z)
open scoped VariableAmbient VariableWitt

noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open VariableSplitGlobalField

/-- All branches may be tested over the same pair of fields. -/
theorem choose {p : Prop}
    (suffices_over : ∀ (M : Type) [Field M] [Finite M] [CharP M 29]
      (i : ZMod 29 →+* M), VariableSplitSamples.Solves 29 i →
      ∀ (L : Type) [Field L] [NumberField L] [Algebra E L]
        [IsSplittingField E L (VariableSplitKummer.radical 29 (centered hz hξ : O))], p) : p := by
  obtain ⟨M,fm,fin,cp,i,solves⟩ := VariableSplitSamples.finite_extension 29 (ZMod 29)
  let G := VariableSplitKummer.radical 29 (centered hz hξ : O)
  let L := G.SplittingField
  let : NumberField L := NumberField.of_module_finite E L
  exact suffices_over M i solves L

#print axioms choose

end
end Proofs.Beal.VariableSplitDepthChoice
