module

public import Proofs.Beal.VariableR301DefectPlaces
public import Proofs.Beal.VariableR301DefectSupport
import Mathlib.Tactic

/-! # Three branch restrictions and passage of the weighted test to the Witt field -/

@[expose] public section
namespace Proofs.Beal.VariableR301DefectLocal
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
open VariableR301DefectRotations (images)
open VariableR301DefectAway (Test Detection)
open VariableR301GlobalField (k signGal)
open VariableR301DepthChoice (I base)
open VariableCusp (Branch)
open VariableAmbient (T)
open scoped VariableAmbient VariableWitt
open VariableR301DefectPlaces (Problem Refute)
open VariableR301DefectSupport (Supported act natural onto)
open VariableR301PlaceWitt (g)
open VariableSplitTameLine (OnLine)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

local notation "Base" => E 301

variable (M : Type) [Field M] [Finite M] [CharP M 43]
variable {m : ℕ} (hm : Good m)
variable {L : Type} [Field L] [NumberField L] [Algebra Base L]
    (τ : Gal(L/Base)) (u : Δ →* Gal(L/ℚ)) (R : Gal(L/ℚ)) (f : L →+* K)
local notation "S" => act (AlgEquiv.toRingEquiv (u s))
local notation "J" => act (AlgEquiv.toRingEquiv (u jIndex))
local notation "tr" => act τ.toRingEquiv
local notation "lifted" => RingHom.comp (g M) f
local notation "ρ" => R.toRingEquiv.toRingHom

theorem extract (br : Branch) (solution : Problem M τ u R f br) :
    ∃ (x : PowerClasses 43 L) (n : ℤ), Supported x ∧
      (∃ p : ℤ, x * J x = (cl L (η br))^p) ∧ ¬ (43:ℤ) ∣ n ∧
      tr x / x = (cl L (η br))^n ∧
      OnLine 43 lifted x (cl L (η br)) ∧
      OnLine 43 ((lifted).comp ρ) x (cl L (η br)) ∧
      OnLine 43 (((lifted).comp ρ).comp ρ) x (cl L (η br)) := by
  obtain ⟨x,n,hn,rel,good,all⟩ := solution
  exact ⟨x,n,VariableR301DefectAway.supported br good,good.2,hn,rel,all 0,all 1,all 3⟩

omit [Algebra Base L] in
theorem compat (comm : ∀ x, f (u s x) = σ (f x)) (x : L) :
    lifted (u s x) = VariableR301WittPlaces.tame M (lifted x) := by
  rw [RingHom.comp_apply,comm,RingHom.comp_apply,VariableR301PlaceWitt.compat]

def InjectiveWeight (m : ℕ) : Prop :=
  ∀ x : PowerClasses 43 K, act σ x = x^weight m → powerMap 43 (g M) x = 1 → x=1

theorem lift_test (comm : ∀ x, f (u s x) = σ (f x))
    (inj : InjectiveWeight M m) (det : Test m τ u f) :
    VariableOrbitCubicTransfer.Detects (G := PowerClasses 43 L) (F := PowerClasses 43 (T 43 M))
      tr J S (powerMap 43 lifted) Supported (weight m) (cl L VariableR301BranchUnit.D) := by
  intro x hx inv wt rel van
  apply det x hx inv wt rel
  apply inj
  · rw [←natural (f:=f) (σ:=σ) (A:=(u s).toRingEquiv) comm,wt,map_pow]
  · obtain ⟨w,rfl⟩ := onto x
    exact van

#print axioms extract
#print axioms compat
#print axioms lift_test

end
end Proofs.Beal.VariableR301DefectLocal
