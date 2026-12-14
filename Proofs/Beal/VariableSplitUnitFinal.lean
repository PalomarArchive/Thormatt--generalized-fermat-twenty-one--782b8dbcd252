module

public import Proofs.Beal.VariableSplitUnitBoundary
public import Proofs.Beal.VariableSplitUnitBranches
public import Proofs.Beal.VariableSplitUnitResidue
import Mathlib.Tactic

/-! # The signed two-place obstruction with the actual unit certificate

The global exterior product has been verified. The local input
still required here is nonvanishing of the given cochain sum for
automorphisms realizing the local functional. The values of the
finite formula are checked separately from that comparison.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitFinal
open NumberField Polynomial VariableR203OrbitUnits VariableR203Kernel
open VariableSplitUnitAction VariableSplitUnitObstruction VariableSplitSection
open VariableSplitKummer VariableSplitCentered VariableSplitInflation VariableSplitVirtualBase
open VariableSplitSymbolAssembled VariableSplitOne VariableCusp VariableSplitUnitBranches
open VariableCover VariableLocalization VariableSplitUnitBoundary VariableSplitUnitRotation
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

variable {L : Type} [Field L] [NumberField L] [Algebra E L]
    [IsSplittingField E L (radical 29 (centered hz hξ : O))]

def Blocked (u : Δ →* Gal(L/ℚ)) (R : Gal(L/ℚ)) (τ : Gal(L/E))
    {K : Type*} [Field K] (f : L →+* K) : Prop :=
  ∀ (br : Branch) (w : Lˣ), Away w →
    act (u jIndex).toRingEquiv (powerClass 29 w) = (powerClass 29 w)⁻¹ →
    act (u s).toRingEquiv (powerClass 29 w) = powerClass 29 w ^ 13 →
    act τ.toRingEquiv (powerClass 29 w) / powerClass 29 w = cl L (η br) →
    powerMap 29 f (powerClass 29 w) = 1 →
    powerMap 29 f (act R.toRingEquiv (powerClass 29 w)) = 1 → False

theorem obstruction {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] (u : Δ →* Gal(L/ℚ))
    (ext : ∀ d, Extends (b d) (u d)) {R : Gal(L/ℚ)} (lift : Extends four R)
    (comm : ∀ d, Function.Commute (u d).toRingEquiv R.toRingEquiv)
    {τ : Gal(L/E)} (ne : τ ≠ 1) {x : L} (nx : x ≠ 0)
    (hx : x^29 = algebraMap E L (algebraMap O E (VariableR203Kernel.t:O)))
    (rot : τ x = algebraMap E L ξ * x)
    {f : L →+* K} {ℓ : Kˣ → ZMod 29}
    (add : ∀ x y, ℓ (x*y) = ℓ x + ℓ y) (test : LocalTest Ω b u A a f ℓ) :
    Blocked u R τ f :=
  fun br _ hw => exclude u ext lift comm ne nx hx rot exterior add test br hw

theorem system (L : Type) [Field L] [NumberField L] [Algebra E L]
    [IsSplittingField E L (radical 29 (centered hz hξ : O))] :
    ∃ (u : Δ →* Gal(L/ℚ)) (R : Gal(L/ℚ)) (τ : Gal(L/E)) (x : L),
      (∀ d, Extends (b d) (u d)) ∧ Extends four R ∧ τ ≠ 1 ∧ x ≠ 0 ∧
      x^29 = algebraMap E L (algebraMap O E (VariableR203Kernel.t:O)) ∧
      τ x = algebraMap E L ξ * x ∧
      ∀ {K : Type} [Field K] [CharZero K] (f : L →+* K) (ℓ : Kˣ → ZMod 29),
        (∀ a b, ℓ (a*b) = ℓ a + ℓ b) →
        LocalTest (AlgebraicClosure K) b u A a f ℓ → Blocked u R τ f := by
  obtain ⟨u,R,ext,lift,comm,_⟩ := exists_lifts L
  obtain ⟨τ,x,ne,nx,hx,rot⟩ := rotate L
  refine ⟨u,R,τ,x,ext,lift,ne,nx,hx,rot,?_⟩
  intro K _ _ f ℓ add test
  exact obstruction u ext lift comm ne nx hx rot add test

#print axioms obstruction
#print axioms system
end
end Proofs.Beal.VariableSplitUnitFinal
