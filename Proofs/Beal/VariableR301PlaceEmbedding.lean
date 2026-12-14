module

public import Proofs.Beal.VariableR301Section
public import Proofs.Beal.VariableR301FlatRoot
public import Proofs.Beal.VariableR301PlaceAction
import Mathlib.Tactic

/-! # Stable realization of each centered radical in the completion at four -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceEmbedding
open NumberField Polynomial VariableOrbitUnits
open VariableR301Centered (ξ hξ t Good)
open VariableSplitSection (Extends)
open scoped VariableR301GlobalField
open VariableR301LiftAction
open VariableR301GlobalField (tameGal)
open VariableR301PlacePrime (K ι)
open VariableR301PlaceAction (σ)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

local notation "Base" => E 301
local instance : CharZero K := charZero_of_injective_ringHom ι.injective

variable {m : ℕ} (hm : Good m)
include hm

theorem exceptional : VariableSplitKummer.Data 43 ξ (t m : O 301) := by
  refine ⟨hξ,(t m).isUnit,nonpower hm,?_⟩
  rw [show hξ.toInteger = VariableR301Centered.w from RingOfIntegers.ext rfl]
  exact VariableR301FlatLift.congruent_one hm

variable (L : Type*) [Field L] [NumberField L] [Algebra Base L] [IsSplittingField Base L (poly m)]

omit [NumberField L] in
theorem embedding : ∃ f : L →+* K, ∀ x, f (algebraMap Base L x) = ι x := by
  obtain ⟨y,hy⟩ := VariableR301FlatRoot.root hm
  obtain ⟨_,α,_,_,hα,_⟩ := rotate hm L
  have h : (poly m).eval₂ ι y = 0 := by
    rw [show poly m = X^43 - C (value m) from rfl,eval₂_sub,eval₂_X_pow,eval₂_C,sub_eq_zero]
    exact hy.symm
  let e := adjoinRootXPowSubCEquiv roots (irreducible hm) hα
  refine ⟨(AdjoinRoot.lift ι y h).comp e.symm.toRingEquiv.toRingHom,?_⟩
  intro x
  change AdjoinRoot.lift ι y h (e.symm (algebraMap Base L x)) = ι x
  rw [show e.symm (algebraMap Base L x) = AdjoinRoot.of (poly m) x from e.symm.commutes x,
    AdjoinRoot.lift_of]

theorem restriction : ∃ (f : L →+* K) (S : Gal(L/ℚ)),
    (∀ x, f (algebraMap Base L x) = ι x) ∧ Extends tameGal S ∧ ∀ x, f (S x) = σ (f x) := by
  obtain ⟨f,hf⟩ := embedding hm L
  let : Algebra L K := f.toAlgebra
  let : IsScalarTower ℚ L K := IsScalarTower.of_algebraMap_eq fun x =>
    (f.toRatAlgHom.commutes x).symm
  have : IsGalois ℚ L := galois hm L
  let S := σ.toRatAlgEquiv.restrictNormal L
  have e (x : L) : f (S x) = σ (f x) := σ.toRatAlgEquiv.restrictNormal_commutes L x
  refine ⟨f,S,hf,?_,e⟩
  intro x
  apply f.injective
  rw [e,hf,hf,VariableR301PlaceAction.action]

#print axioms exceptional
#print axioms embedding
#print axioms restriction

end
end Proofs.Beal.VariableR301PlaceEmbedding
