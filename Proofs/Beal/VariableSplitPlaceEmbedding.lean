module

public import Proofs.Beal.VariableSplitPlaceData
public import Proofs.Beal.VariableSplitUnitRotation
import Mathlib.Tactic

/-! # Compatible embedding of the exceptional extension in the completion -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceEmbedding
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceAction VariableR203Kernel
open VariableSplitComplement VariableSplitCentered VariableSplitKummer VariableSplitUnitRotation
open Polynomial NumberField
open scoped VariableSplitAuxiliary
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ
local instance : CharZero K := charZero_of_injective_ringHom ι.injective

variable (L : Type) [Field L] [NumberField L] [Algebra E L]
    [IsSplittingField E L (radical 29 (centered hz hξ : O))]

theorem embedding : ∃ f : L →+* K, ∀ x, f (algebraMap E L x) = ι x := by
  obtain ⟨y,hy⟩ := VariableSplitPlacePrime.radical
  obtain ⟨_,α,_,_,hα,_⟩ := rotate L
  let p := radical 29 (centered hz hξ : O)
  have h : p.eval₂ ι y = 0 := by
    rw [show p = X^29 - C (algebraMap O E (VariableR203Kernel.t:O)) from rfl,
      eval₂_sub,eval₂_X_pow,eval₂_C,sub_eq_zero]
    exact hy.symm
  let u := exceptional hz hξ
  let e := adjoinRootXPowSubCEquiv u.roots u.irreducible hα
  refine ⟨(AdjoinRoot.lift ι y h).comp e.symm.toRingEquiv.toRingHom,?_⟩
  intro x
  change AdjoinRoot.lift ι y h (e.symm (algebraMap E L x)) = ι x
  rw [show e.symm (algebraMap E L x) = AdjoinRoot.of p x from e.symm.commutes x,
    AdjoinRoot.lift_of]

theorem restriction : ∃ (f : L →+* K) (S : Gal(L/ℚ)),
    (∀ x, f (algebraMap E L x) = ι x) ∧ Lifts E S ∧ ∀ x, f (S x) = σ (f x) := by
  obtain ⟨f,hf⟩ := embedding L
  let : Algebra L K := f.toAlgebra
  let : IsScalarTower ℚ L K := IsScalarTower.of_algebraMap_eq fun x =>
    (f.toRatAlgHom.commutes x).symm
  have : IsGalois ℚ L := VariableSplitLiftAction.galois hz hξ L
  let S := σ.toRatAlgEquiv.restrictNormal L
  have e (x : L) : f (S x) = σ (f x) := σ.toRatAlgEquiv.restrictNormal_commutes L x
  refine ⟨f,S,hf,?_,e⟩
  intro x
  apply f.injective
  rw [e,hf,hf,VariableSplitPlaceAction.action]

#print axioms embedding
#print axioms restriction

end
end Proofs.Beal.VariableSplitPlaceEmbedding
