module

public import Proofs.Beal.VariableSplitWittGal
public import Proofs.Beal.VariableSplitWittTransport
public import Proofs.Beal.VariableSplitPlaceObstruction
import Mathlib.Tactic

/-! # The signed two-place obstruction in every unramified coefficient extension -/

@[expose] public section
namespace Proofs.Beal.VariableSplitWittBlocked
open Polynomial NumberField VariableR203OrbitUnits VariableR203Kernel VariableSplitUnitAction
open VariableSplitPlacePrime VariableSplitWittTame VariableSplitUnitFinal VariableSplitSection
open VariableSplitDefectInflate VariableSplitCentered
open VariableAmbient (T Z)
open scoped VariableAmbient VariableWitt

noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ
variable {M : Type*} [Field M] [Finite M] [CharP M 29] (i : F →+* M)

local instance : CharZero K := charZero_of_injective_ringHom ι.injective

def g : K →+* T 29 M :=
  (VariableSplitWittInclude.ext i).comp VariableSplitWittEquiv.equiv.toRingHom

theorem descends : Descends (g i) (tame M) := by
  intro z h
  obtain ⟨a,ha⟩ := VariableSplitWittGal.descent i z fun ρ point comm =>
    h ρ (fun y => point _) comm
  refine ⟨VariableSplitWittEquiv.equiv.symm a,?_⟩
  simp only [g,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply,ha]

theorem square : VariableSplitPlaceAction.σ χ = χ^2 := by
  rw [χ,VariableSplitPlaceAction.action,VariableSplitComplement.delta_twentynine E hξ.pow_eq_one,
    map_pow]

variable (L : Type) [Field L] [NumberField L] [Algebra E L]
    [IsSplittingField E L (VariableSplitKummer.radical 29 (centered hz hξ : O))]

theorem blocked :
    ∃ (f : L →+* T 29 M) (u : Δ →* Gal(L/ℚ)) (R : Gal(L/ℚ)) (τ : Gal(L/E)),
      (∀ y, f (algebraMap E L y) = g i (ι y)) ∧ (∀ y, f (u s y) = tame M (f y)) ∧
      (∀ d, Extends (b d) (u d)) ∧ Extends four R ∧
      Function.Commute (u s).toRingEquiv R.toRingEquiv ∧ τ ≠ 1 ∧ Blocked u R τ f := by
  obtain ⟨f,u,R,τ,_,_,hf,compat,ex,fr,comm,_,_,_,nt,_,_,_,bl⟩ :=
    VariableSplitPlaceObstruction.obstruction L
  refine ⟨(g i).comp f,u,R,τ,fun y => congrArg (g i) (hf y),?_,ex,fr,comm s,nt,?_⟩
  · intro y
    rw [RingHom.comp_apply,compat]
    exact VariableSplitWittTransport.compat_ext i _
  · exact transfer (g i) VariableSplitPlaceAction.σ (tame M)
      (VariableSplitWittTransport.compat_ext i) (descends i) (hξ.map_of_injective ι.injective)
      square compat (comm s) bl

#print axioms descends
#print axioms blocked

end
end Proofs.Beal.VariableSplitWittBlocked
