module

public import Proofs.Beal.VariableSplitDepthProfile
public import Proofs.Beal.VariableSplitGlobalPoint
public import Proofs.Beal.VariableSplitGlobalCompare
import Mathlib.Tactic

/-! # Two possible tame weights for the image at every residue root -/

@[expose] public section
namespace Proofs.Beal.VariableSplitDepthInterior
open NumberField VariableDescent VariableLocalization VariableRealFactor VariableCusp VariableCover
open VariableSplitGlobalField VariableSplitGlobalCurve VariableSplitGlobalPoint
open VariableSplitDepthProfile VariableSplitWittDisk
open VariableR203OrbitUnits (E)
open VariableAwayAssembly (f)
open scoped VariableAmbient VariableWitt
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8500

variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {7} ℚ B]
    [IsCMField B] {v : B} {hv : IsPrimitiveRoot v 7} {br : Branch}
    {M : Type*} [Field M] [Finite M] [CharP M 29]
    {i : ZMod 29 →+* M} (solves : VariableSplitSamples.Solves 29 i)
    {a b : ℤ} {U U₀ : Option (F B × F B)}

local notation "G" => ClassGroup (Cover 29 (d hv br))

include solves in
theorem allowed {w : ZMod 29} (hw : IsPrimitiveRoot w 7)
    (global : Global hv 29 a b br U U₀) (n : ℕ) (P : G)
    (eq : (diff hv br)^[n] P = W global) (lt : n < 28*br.depth 29 a b) :
    VariableSplitGlobalCompare.Allowed σ (charAt hv br P)
      (f E h (hw.map_of_injective i.injective)) := by
  let hi := hw.map_of_injective i.injective
  let _ := local_dedekind h br odd hi
  obtain ⟨e,A,root,_⟩ := profile E h hv br odd solves hw global (hb hv br) (beta_eq hv br) n P eq
  have loc := VariableSplitDepthWitt.interior h br odd hi _ A lt root
  rw [e] at loc
  exact VariableSplitGlobalCompare.allowed (f E h hi) (VariableSplitWittTame.tame M).toRingHom
    (compat hi) loc

#print axioms allowed
end
end Proofs.Beal.VariableSplitDepthInterior
