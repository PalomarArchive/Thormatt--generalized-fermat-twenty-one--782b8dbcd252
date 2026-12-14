module

public import Proofs.Beal.VariableSplitPlaceEmbedding
public import Proofs.Beal.VariableSplitPlaceLocal
public import Proofs.Beal.VariableSplitUnitFinal
public import Proofs.Beal.VariableSplitUnitComparison
import Mathlib.Tactic

/-! # From the local computation to the global three-branch obstruction -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceSystem
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceData VariableSplitPlaceLocal
open VariableSplitPlaceEmbedding VariableSplitUnitFinal VariableSplitUnitComparison
open VariableR203Kernel VariableSplitUnitAction VariableSplitUnitWord VariableSplitUnitLocalData
open VariableSplitKummer VariableSplitCentered VariableSplitSection VariableSplitEquivariant
open Polynomial NumberField
open scoped Pointwise
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ
local instance : CharZero K := charZero_of_injective_ringHom ι.injective

variable (L : Type) [Field L] [NumberField L] [Algebra E L]
    [IsSplittingField E L (VariableSplitKummer.radical 29 (centered hz hξ : O))]

def Exclusion : Prop :=
  ∃ (f : L →+* K) (u : Δ →* Gal(L/ℚ)) (R : Gal(L/ℚ)) (τ : Gal(L/E)) (x : L)
      (W : Prime29 E → Ideal (𝓞 L)),
    (∀ z, f (algebraMap E L z) = ι z) ∧ (∀ z, f (u s z) = VariableSplitPlaceAction.σ (f z)) ∧
    (∀ d, Extends (b d) (u d)) ∧ Extends four R ∧
    (∀ d, Function.Commute (u d).toRingEquiv R.toRingEquiv) ∧
    (∀ q, (W q).IsPrime ∧ (W q).LiesOver q.val ∧ u s • W q = W q) ∧
    (∀ d q, W (move (b d) q) = u d • W q) ∧ (∀ q, W (move four q) = R • W q) ∧
    τ ≠ 1 ∧ x ≠ 0 ∧ x^29 = algebraMap E L T ∧ τ x = algebraMap E L ξ * x ∧
    Blocked u R τ f

theorem system (h : Base ι) (p : h.P = data) (r : h.R = VariableSplitFiltrationFirst.R data)
    (pr : PrincipalLog h) (a : AtDepth h) (nz : h.Nonzero Ω) : Exclusion L := by
  obtain ⟨f,S,hf,lift,eq⟩ := restriction L
  obtain ⟨u,R,W,e,ext,hr,comm,_,hw,hm,hrw⟩ := VariableSplitUnitRotation.system lift
  obtain ⟨τ,x,ne,nx,hx,rot⟩ := VariableSplitUnitRotation.rotate L
  refine ⟨f,u,R,τ,x,W,hf,by rw [e];exact eq,ext,hr,comm,by rw [e];exact hw,hm,hrw,
    ne,nx,hx,rot,?_⟩
  exact obstruction u ext hr comm ne nx hx rot h.additive
    (localTest h (cutoff h p r pr a) nz u ext f hf hx)

#print axioms system

end
end Proofs.Beal.VariableSplitPlaceSystem
