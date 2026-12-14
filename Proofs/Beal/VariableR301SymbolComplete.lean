module

public import Proofs.Beal.VariableR301SymbolCriterion
public import Proofs.Beal.VariableOrbitSymbolProjector
public import Proofs.Beal.VariableR301SymbolUnits
import Mathlib.Tactic

/-! # Second obstruction from a signed exterior certificate

This isolates the arithmetic inputs. A nonzero evaluation of the
weighted sum at a local lift contradicts triviality of any signed
virtual solution of the same cyclic difference. The auxiliary roots,
exterior identity and local evaluation are explicit hypotheses.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301SymbolComplete
open VariableOrbitSymbolTower VariableOrbitSymbolProjector VariableR301SymbolUnits
open VariableSplitSymbolCochain VariableOrbitSymbolRestriction VariableSplitCocycle
open NumberField IsDedekindDomain Polynomial VariableOrbitUnits
open VariableR301LiftWeights (weight)
open VariableR301LiftAction (poly)
open VariableR301GlobalField (tameGal signGal j tame_ξ)
open VariableR301Admissible (hξ)
open VariableSplitSection (Extends)
open VariableSplitInflation (extUnit)
open VariableOrbitSevenVirtual (Away)
open VariableOrbitSymbolAction
open VariableOrbitSymbolKummer VariableOrbitSymbolAction VariableOrbitSymbolDetect
open VariableCover VariableExclusion VariableLocalization
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
local notation "E" => VariableOrbitUnits.E 301
variable {m : ℕ} (hm : VariableR301Centered.Good m)

variable {L M : Type} [Field L] [Field M] [NumberField L] [NumberField M]
  [Algebra E L] [IsSplittingField E L (poly m)]
  [Algebra L M] [IsGalois L M]

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local instance : NeZero (2:ZMod 43) := ⟨by decide⟩
variable [Algebra E M] [IsScalarTower E L M]

include hm in
theorem obstruction
    {τ : Gal(L/E)} (ne : τ ≠ 1) {S J : Gal(L/ℚ)} (hS : Extends tameGal S)
    (uniq : VariableR301SymbolCriterion.Unique S J τ m)
    {t : Gal(M/E)} (lift : ∀ x, t (algebraMap L M x) = algebraMap L M (τ x))
    {ξ : M} (prim : IsPrimitiveRoot ξ 43) (fix : ∀ g : Gal(M/E), g ξ = ξ)
    {T η : Gal(M/E) → ZMod 43} {u : L} (hu : u ≠ 0)
    (rotate : algebraMap L M (τ u) = ξ * algebraMap L M u)
    (root : ∀ g, g (algebraMap L M u) = ξ^(T g).val * algebraMap L M u)
    {y : Eˣ} (hy : Represents ξ η y) (ay : Away 7 43 (extUnit E L y))
    {I : Type*} [Fintype I] {α β γ : I → M}
    (D : ∀ i, Data 43 Gal(M/E) ξ (α i) (β i) (γ i)) (a : I → ZMod 43)
    (arg : ∀ i, Argument (α i ^ 43))
    (boundary : ∀ g t, ∑ i, a i * wedge (D i).m (D i).n g t = wedge T η g t)
    {s j' : M ≃+* M}
    (es : ∀ x, s (algebraMap L M x) = algebraMap L M (S.toRingEquiv x))
    (ej : ∀ x, j' (algebraMap L M x) = algebraMap L M (J.toRingEquiv x))
    (sξ : s ξ = ξ^3) (jξ : j' ξ = ξ)
    (os : Orbit s (3^m) α β a) (oj : Orbit j' (-1) α β a)
    {K Ω : Type*} [Field K] [Field Ω]
    (f : L →+* K) (i : K →+* Ω) (r : M →+* Ω)
    (ex : ∀ z, r (algebraMap L M z) = i (f z))
    (g : Gal(M/L))
    (lifts : ∀ a b, r a = i b → g a = a) (nz : sum D a (lower E L M g) ≠ 0)
    {w : Lˣ} (hw : Away 7 43 w)
    (nw : act 43 J.toRingEquiv (powerClass 43 w) = (powerClass 43 w)⁻¹)
    (tw : act 43 S.toRingEquiv (powerClass 43 w) = powerClass 43 w ^ weight m)
    (same : act 43 τ.toRingEquiv (powerClass 43 w) / powerClass 43 w = powerClass 43 (extUnit E L y)) :
    powerMap 43 f (powerClass 43 w) ≠ 1 := by
  obtain ⟨x,hx,eq⟩ := from_boundary lift prim fix hu rotate root hy (defect D a boundary)
  refine VariableR301SymbolCriterion.test hm ne hS uniq prim hx (supported D a arg)
    es ej sξ jξ ?_ ?_ ay eq f i r ex g (fix (lower E L M g)) lifts (neg_ne_zero.mpr nz)
    hw nw tw same
  · intro b
    simpa only [Nat.cast_ofNat] using projected sξ es D os b
  · intro b
    simpa only [Nat.cast_one,one_pow,one_mul,neg_one_mul] using
      projected (show j' ξ = ξ^1 by rw [jξ,pow_one]) ej D oj b

#print axioms obstruction
end
end Proofs.Beal.VariableR301SymbolComplete
