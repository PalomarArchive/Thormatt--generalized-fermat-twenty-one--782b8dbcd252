module

public import Proofs.Beal.VariableSplitCentered
public import Mathlib.FieldTheory.KummerExtension
import Mathlib.Tactic

/-! # Cyclic extension cut out by the exceptional unit

Use the centered unit so that the input lies in 1 + (ξ−1)^(p+1).
Generically the hypotheses below produce a cyclic extension of degree p.
We retain a rotation τ sending a chosen pth root α to ξα.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitKummer
open NumberField Polynomial
open scoped VariableSplitAuxiliary
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E]

abbrev radical (p : ℕ) (u : 𝓞 E) : E[X] := X^p - C (algebraMap (𝓞 E) E u)

structure Data (p : ℕ) [Fact p.Prime] (ζ : E) (u : 𝓞 E) : Prop where
  root : IsPrimitiveRoot ζ p
  unit : IsUnit u
  nonpower : ¬ ∃ w : E, algebraMap (𝓞 E) E u = w^p
  congruent : (root.toInteger-1)^(p+1) ∣ u-1

namespace Data
variable {ζ : E} {u : 𝓞 E} (h : Data p ζ u)
include h

theorem irreducible : Irreducible (radical p u) := by
  apply irreducible_X_pow_sub_C_of_prime Fact.out
  exact fun w e => h.nonpower ⟨w,e.symm⟩

theorem roots : (primitiveRoots p E).Nonempty :=
  ⟨ζ,(mem_primitiveRoots (Fact.out : p.Prime).pos).mpr h.root⟩

variable (L : Type*) [Field L] [Algebra E L] [IsSplittingField E L (radical p u)]

theorem extension : IsGalois E L ∧ IsCyclic Gal(L/E) ∧ Module.finrank E L = p :=
  ⟨isGalois_of_isSplittingField_X_pow_sub_C h.roots h.irreducible L,
   isCyclic_of_isSplittingField_X_pow_sub_C h.roots h.irreducible L,
   finrank_of_isSplittingField_X_pow_sub_C h.roots h.irreducible L⟩

theorem card : Nat.card Gal(L/E) = p := by
  have := IsSplittingField.finiteDimensional L (radical p u)
  have := (h.extension L).1
  rw [IsGalois.card_aut_eq_finrank, (h.extension L).2.2]

theorem rotation : ∃ (τ : Gal(L/E)) (α : L),
    α^p = algebraMap E L (algebraMap (𝓞 E) E u) ∧ τ α = algebraMap E L ζ * α := by
  let a := algebraMap (𝓞 E) E u
  let τ := (autEquivZmod h.irreducible L h.root).symm (Multiplicative.ofAdd (1 : ZMod p))
  let α := rootOfSplitsXPowSubC (NeZero.pos p) a L
  have he : α^p = algebraMap E L a := rootOfSplitsXPowSubC_pow a L
  refine ⟨τ, α, he, ?_⟩
  simpa only [Nat.cast_one, pow_one, Algebra.smul_def] using
    autEquivZmod_symm_apply_natCast h.irreducible L he h.root 1

end Data

open VariableSplitCentered
variable [NumberField E] {Z ξ : E} (hZ : IsPrimitiveRoot Z 7) (hξ : IsPrimitiveRoot ξ 29)
variable [IsCyclotomicExtension {203} ℚ E]

theorem exceptional : Data 29 ξ (centered hZ hξ : 𝓞 E) :=
  ⟨hξ,(centered hZ hξ).isUnit,nonpower hZ hξ,congruent_one hZ hξ⟩

theorem extension (L : Type*) [Field L] [Algebra E L]
    [IsSplittingField E L (radical 29 (centered hZ hξ : 𝓞 E))] :
    IsGalois E L ∧ IsCyclic Gal(L/E) ∧ Module.finrank E L = 29 :=
  (exceptional hZ hξ).extension L

#print axioms Data.irreducible
#print axioms Data.extension
#print axioms Data.rotation
#print axioms exceptional
#print axioms extension
end
end Proofs.Beal.VariableSplitKummer
