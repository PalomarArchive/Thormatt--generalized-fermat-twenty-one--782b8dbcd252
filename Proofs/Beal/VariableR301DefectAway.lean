module

public import Proofs.Beal.VariableR301BranchTransfer
public import Proofs.Beal.VariableR301PlaceEmbedding
import Mathlib.Tactic

/-! # Branch-independent detection of a single virtual difference at each weight -/

@[expose] public section
namespace Proofs.Beal.VariableR301DefectAway
open NumberField Polynomial VariableCover VariableLocalization
open VariableOrbitUnits (E O)
open VariableR301Centered (Good ξ t)
open VariableR301LiftAction (poly value)
open VariableR301LiftWeights (weight)
open VariableR301UnitAction (Δ b s jIndex two)
open VariableR301PlacePrime (K ι)
open VariableR301PlaceAction (σ)
open VariableR301BranchTransfer (cl)
open VariableR301Admissible (β η)
open VariableSplitSection (Extends)
open VariableExclusion (powerClass)
open scoped VariableR301GlobalField
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

local notation "Base" => E 301

/-- One weighted detection condition for a given choice of lifts and prime. -/
def Test {L : Type} [Field L] [NumberField L] [Algebra Base L] (m : ℕ) (τ : Gal(L/Base))
    (u : Δ →* Gal(L/ℚ)) (f : L →+* K) : Prop :=
  VariableOrbitCubicTransfer.Detects (G := PowerClasses 43 L) (F := PowerClasses 43 K)
    (powerMap 43 τ.toRingEquiv.toRingHom)
    (powerMap 43 (u jIndex).toRingEquiv.toRingHom)
    (powerMap 43 (u s).toRingEquiv.toRingHom)
    (powerMap 43 f)
    (fun x => ∃ w : Lˣ, powerClass 43 w = x ∧ VariableOrbitSevenVirtual.Away 7 43 w)
    (weight m) (cl L VariableR301BranchUnit.D)

/-- The equation and the local test are independent of the branch and
of the finite extension used for the tangent samples. -/
def Detection (m : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [Algebra Base L] [IsSplittingField Base L (poly m)]
    (τ : Gal(L/Base)) (a : L) (u : Δ →* Gal(L/ℚ)) (R : Gal(L/ℚ)) (f : L →+* K),
    τ ≠ 1 → a ≠ 0 → a^43 = algebraMap Base L (value m) → τ a = algebraMap Base L ξ * a →
    (∀ d, Extends (b d) (u d)) → Extends two R →
    (∀ d, Function.Commute (u d).toRingEquiv R.toRingEquiv) → R^3=1 →
    (∀ x, f (algebraMap Base L x) = ι x) → (∀ x, f (u s x) = σ (f x)) →
    Test m τ u f

variable {L : Type} [Field L] [NumberField L] [Algebra Base L]

/-- The signed solution has valuation orders divisible by 43 away from seven. -/
theorem supported (br : VariableCusp.Branch) {J : L →+* L} {x : PowerClasses 43 L}
    (h : VariableSplitTameSign.Good 43 (algebraMap Base L (β br)) J (cl L (η br)) x) :
    ∃ w : Lˣ, powerClass 43 w = x ∧ VariableOrbitSevenVirtual.Away 7 43 w := by
  obtain ⟨w,e,_⟩ := h.1
  exact ⟨w,e.symm,VariableR301Admissible.virtual_away br h.1 e.symm⟩

#print axioms supported

end
end Proofs.Beal.VariableR301DefectAway
