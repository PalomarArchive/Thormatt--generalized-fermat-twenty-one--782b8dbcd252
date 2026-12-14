module

public import Proofs.Beal.VariableSplitWittGenerator
public import Proofs.Beal.VariableSplitWittBlocked
import Mathlib.Tactic

/-! # The two obstructed embeddings specialize at the required seventh roots -/

@[expose] public section
namespace Proofs.Beal.VariableSplitWittPlaces
open Polynomial NumberField VariableR203OrbitUnits VariableR203Kernel VariableSplitUnitAction
open VariableSplitPlacePrime VariableSplitWittTame VariableSplitUnitFinal VariableSplitSection
open VariableSplitDefectInflate VariableSplitCentered
open VariableAmbient (T Z)
open scoped VariableAmbient VariableWitt

noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open VariableSplitGlobalField
variable {M : Type*} [Field M] [Finite M] [CharP M 29] (i : F →+* M)

open VariableSplitDepthSeven (prim prim4)
open VariableSplitWittBlocked (g)
local notation "A" => VariableAwayAssembly.f E h (prim.map_of_injective i.injective)
local notation "B" => VariableAwayAssembly.f E h (prim4.map_of_injective i.injective)

theorem first : ∀ y, g i (ι y) = A y := by
  apply VariableSplitWittGenerator.ext _ ((g i).comp ι)
  · rw [map_ofNat]
    exact VariableSplitWittTransport.ext_w i
  · exact VariableSplitWittTransport.ext_χ i

theorem fourth : ∀ y, g i (ι (four y)) = B y := by
  apply VariableSplitWittGenerator.ext _ (((g i).comp ι).comp four.toRingEquiv.toRingHom)
  · change g i (ι (four z))=_
    have e : g i (ι z) = Z 29 (7:M) := VariableSplitWittTransport.ext_w i
    rw [four_z,map_pow,map_pow,map_pow i,map_ofNat,e,Z,Z,VariableWitt.liftRoot_pow,map_pow]
  · change g i (ι (four ξ))=_
    rw [four_ξ]
    exact VariableSplitWittTransport.ext_χ i

variable (L : Type) [Field L] [NumberField L] [Algebra E L]
    [IsSplittingField E L (VariableSplitKummer.radical 29 (centered hz hξ : O))]

theorem places :
    ∃ (f : L →+* T 29 M) (u : Δ →* Gal(L/ℚ)) (R : Gal(L/ℚ)) (τ : Gal(L/E)),
      (∀ y, f (algebraMap E L y) = A y) ∧
      (∀ y, (f.comp R.toRingEquiv.toRingHom) (algebraMap E L y) = B y) ∧
      (∀ y, f (u s y) = tame M (f y)) ∧ (∀ d, Extends (b d) (u d)) ∧
      Function.Commute (u s).toRingEquiv R.toRingEquiv ∧ τ ≠ 1 ∧ Blocked u R τ f := by
  obtain ⟨f,u,R,τ,hf,c,e,er,comm,nt,bl⟩ := VariableSplitWittBlocked.blocked i L
  refine ⟨f,u,R,τ,fun y => (hf y).trans (first i y),?_,c,e,comm,nt,bl⟩
  intro y
  change f (R (algebraMap E L y)) = _
  rw [er,hf,fourth]

#print axioms first
#print axioms fourth
#print axioms places

end
end Proofs.Beal.VariableSplitWittPlaces
