module

public import Proofs.Beal.VariableSplitDepthInterior
public import Proofs.Beal.VariableSplitGlobalCandidate
public import Proofs.Beal.VariableSplitDepthDouble
public import Proofs.Beal.VariableSplitWittKernel
public import Proofs.Beal.VariableSplitWittPlaces
public import Proofs.Beal.VariableSplitDefectTransfer
import Mathlib.Tactic

/-! # Eliminating a nontrivial character at any interior division -/

@[expose] public section
namespace Proofs.Beal.VariableSplitDepthExclusion
open Polynomial NumberField
open VariableR203OrbitUnits (E O)
open VariableR203Kernel (hz hξ)
open VariableSplitUnitAction (ξ)
open VariableSplitCentered (centered)
open VariableCover VariableLocalization VariableRealFactor VariableCusp
open VariableAmbient (T Z)
open scoped VariableAmbient VariableWitt
open VariableSplitGlobalCurve VariableSplitGlobalPoint
open VariableSplitDepthProfile (local_dedekind)
open VariableSplitDepthSeven (prim prim4)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open VariableSplitGlobalField

variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {7} ℚ B]
    [IsCMField B] {v : B} {hv : IsPrimitiveRoot v 7} {br : Branch}
    {P P₀ : Option (F B × F B)} {a b : ℤ} (global : Global hv 29 a b br P P₀)
variable {M : Type} [Field M] [Finite M] [CharP M 29] {i : ZMod 29 →+* M}
    (solves : VariableSplitSamples.Solves 29 i)
variable (L : Type) [Field L] [NumberField L] [Algebra E L]
    [IsSplittingField E L (VariableSplitKummer.radical 29 (centered hz hξ : O))]

include solves L in
theorem inside (n : ℕ) (Q : ClassGroup (Cover 29 (d hv br))) (lt : n < 28*br.depth 29 a b)
    (eq : (diff hv br)^[n] Q = W global) (nz : charAt hv br Q ≠ 1) : False := by
  have hc := VariableSplitGlobalCandidate.candidate global n Q eq
  have all : VariableSplitWittAllowed.AtAll i σ (charAt hv br Q) :=
    fun hw => VariableSplitDepthInterior.allowed solves hw global n Q eq lt
  obtain ⟨_,gap,dies⟩ := VariableSplitWittKernel.restrict i hc all L lt nz
  have two : n+2 ≤ 28*br.depth 29 a b := (Nat.add_le_add_left (by decide : 2 ≤ 19) n).trans gap
  obtain ⟨f,u,R,τ,hf,hg,c,e,comm,nt,bl⟩ := VariableSplitWittPlaces.places i L
  let _ := extended hv br L
  let _ := local_dedekind h br odd (prim.map_of_injective i.injective)
  let _ := local_dedekind h br odd (prim4.map_of_injective i.injective)
  have one := VariableSplitDepthDouble.first solves f hf global n Q eq two dies
  have four := VariableSplitDepthDouble.fourth solves (f.comp R.toRingEquiv.toRingHom) hg
    global n Q eq two dies
  exact VariableSplitDefectTransfer.excluded e comm c bl nt fix br (hb hv br)
    _ _ Q nz dies one four

#print axioms inside

end
end Proofs.Beal.VariableSplitDepthExclusion
