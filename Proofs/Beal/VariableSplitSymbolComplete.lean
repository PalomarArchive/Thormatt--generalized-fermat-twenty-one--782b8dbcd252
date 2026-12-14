module

public import Proofs.Beal.VariableSplitSymbolCriterion
public import Proofs.Beal.VariableSplitSymbolProjector
public import Proofs.Beal.VariableSplitSymbolUnits
import Mathlib.Tactic

/-! # Second obstruction from a signed exterior certificate

This isolates the arithmetic inputs. A nonzero evaluation of the
weighted sum at a local lift contradicts triviality of any signed
virtual solution of the same cyclic difference. The auxiliary roots,
exterior identity and local evaluation are explicit hypotheses.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolComplete
open VariableSplitSymbolTower VariableSplitSymbolProjector VariableSplitSymbolUnits
open VariableSplitSymbolCochain VariableSplitSymbolRestriction VariableSplitCocycle
open NumberField IsDedekindDomain Polynomial VariableR203OrbitUnits VariableR203Kernel
open VariableSplitKummer VariableSplitCentered VariableSplitComplement
open VariableSplitInflation VariableSplitVirtualBase VariableSplitLiftWeights
open VariableSplitSymbolKummer VariableSplitSymbolAction VariableSplitSymbolDetect
open VariableCover VariableExclusion VariableLocalization
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

variable {L M : Type} [Field L] [Field M] [NumberField L] [NumberField M]
  [Algebra E L] [IsSplittingField E L (radical 29 (centered hz hξ : O))]
  [Algebra L M] [IsGalois L M]

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
variable [Algebra E M] [IsScalarTower E L M]

theorem obstruction
    {τ : Gal(L/E)} (ne : τ ≠ 1) {S J : Gal(L/ℚ)} (hS : Lifts E S)
    (hJ : ∀ x, J (algebraMap E L x) = algebraMap E L (j x))
    {t : Gal(M/E)} (lift : ∀ x, t (algebraMap L M x) = algebraMap L M (τ x))
    {ξ : M} (prim : IsPrimitiveRoot ξ 29) (fix : ∀ g : Gal(M/E), g ξ = ξ)
    {T η : Gal(M/E) → ZMod 29} {u : L} (hu : u ≠ 0)
    (rotate : algebraMap L M (τ u) = ξ * algebraMap L M u)
    (root : ∀ g, g (algebraMap L M u) = ξ^(T g).val * algebraMap L M u)
    {y : Eˣ} (hy : Represents ξ η y) (ay : Away (extUnit E L y))
    {I : Type*} [Fintype I] {α β γ : I → M}
    (D : ∀ i, Data 29 Gal(M/E) ξ (α i) (β i) (γ i)) (a : I → ZMod 29)
    (arg : ∀ i, Argument (α i ^ 29))
    (boundary : ∀ g t, ∑ i, a i * wedge (D i).m (D i).n g t = wedge T η g t)
    {s j' : M ≃+* M}
    (es : ∀ x, s (algebraMap L M x) = algebraMap L M (S.toRingEquiv x))
    (ej : ∀ x, j' (algebraMap L M x) = algebraMap L M (J.toRingEquiv x))
    (sξ : s ξ = ξ^2) (jξ : j' ξ = ξ)
    (os : Orbit s (2^19) α β a) (oj : Orbit j' (-1) α β a)
    {K Ω : Type*} [Field K] [Field Ω]
    (f : L →+* K) (i : K →+* Ω) (r : M →+* Ω)
    (ex : ∀ z, r (algebraMap L M z) = i (f z))
    (g : Gal(M/L))
    (lifts : ∀ a b, r a = i b → g a = a) (nz : sum D a (lower E L M g) ≠ 0)
    {w : Lˣ} (hw : Away w)
    (nw : act J.toRingEquiv (powerClass 29 w) = (powerClass 29 w)⁻¹)
    (tw : act S.toRingEquiv (powerClass 29 w) = powerClass 29 w ^ 13)
    (same : act τ.toRingEquiv (powerClass 29 w) / powerClass 29 w = powerClass 29 (extUnit E L y)) :
    powerMap 29 f (powerClass 29 w) ≠ 1 := by
  obtain ⟨x,hx,eq⟩ := from_boundary lift prim fix hu rotate root hy (defect D a boundary)
  refine VariableSplitSymbolCriterion.test ne hS hJ prim hx (supported D a arg)
    es ej sξ jξ ?_ ?_ ay eq f i r ex g (fix (lower E L M g)) lifts (neg_ne_zero.mpr nz)
    hw nw tw same
  · intro b
    simpa only [Nat.cast_ofNat] using projected sξ es D os b
  · intro b
    simpa only [Nat.cast_one,one_pow,one_mul,neg_one_mul] using
      projected (show j' ξ = ξ^1 by rw [jξ,pow_one]) ej D oj b

#print axioms obstruction
end
end Proofs.Beal.VariableSplitSymbolComplete
