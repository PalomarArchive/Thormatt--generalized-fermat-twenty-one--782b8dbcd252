module

public import Proofs.Beal.VariableSplitSymbolAction
public import Proofs.Beal.VariableSplitSymbolCochain
import Mathlib.Tactic

/-! # From Steinberg data with a prescribed boundary to the cyclic difference

The hypotheses specify actual roots and a weighted exterior identity.
After restriction, the cochain gives a Kummer class, with the sign
determined by inverse conjugation.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolRestriction
open VariableSplitSymbolCochain VariableSplitCocycle VariableSplitSymbolKummer
open VariableSplitSymbolAction VariableSplitInflation
open VariableExclusion (powerClass)
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : NeZero (2:ZMod 29) := ⟨by decide⟩
set_option maxHeartbeats 1500000

variable {M G : Type*} [Field M] [Group G] {ξ : M}

section Certificate
variable [MulSemiringAction G M] {ι : Type*} [Fintype ι]
    {α β γ : ι → M} (D : ∀ i, Data 29 G ξ (α i) (β i) (γ i)) (a : ι → ZMod 29)

def sum (g : G) : ZMod 29 :=
  ∑ i, a i * alternating (D i).c (D i).m (D i).n g

theorem defect {T η : G → ZMod 29}
    (boundary : ∀ g t, ∑ i, a i * wedge (D i).m (D i).n g t = wedge T η g t) :
    Defect (sum D a) T η :=
  weighted a _ _ (fun i => alternating (D i).c (D i).m (D i).n) T η
    (fun i => single (D i).m_mul (D i).n_mul (D i).c_mul) boundary

end Certificate

variable {L : Type*} [Field L] [Algebra L M] [FiniteDimensional L M] [IsGalois L M]
    (ι : Gal(M/L) →* G) {C T η : G → ZMod 29} {τ : L ≃+* L} {S : M ≃+* M}
    (ex : ∀ x, S (algebraMap L M x) = algebraMap L M (τ x))

theorem construct (hξ : IsPrimitiveRoot ξ 29) (fix : ∀ g : Gal(M/L), g ξ = ξ)
    (hT : Law T) (hη : Law η) (hC : Defect C T η) (zero : ∀ g, T (ι g) = 0)
    {t : G} (one : T t = 1) (conj : ∀ g, ι (conjugate ex g) = t⁻¹ * ι g * t)
    (hs : S ξ = ξ) {y : Lˣ} (hy : Represents ξ (fun g => η (ι g)) y) :
    ∃ x : Lˣ, Represents ξ (fun g => -C (ι g)) x ∧
      act τ (powerClass 29 x) / powerClass 29 x = powerClass 29 y := by
  have law : Law (fun g => -C (ι g)) := by
    intro g t
    simp only [map_mul]
    exact restriction hC (zero g) (zero t)
  obtain ⟨x,hx⟩ := realize hξ fix law
  refine ⟨x,hx,diff ex hξ hs hx hy ?_⟩
  intro g
  rw [conj]
  exact difference hC hT hη (zero g) one

theorem weighted_class [MulSemiringAction G M] {I : Type*} [Fintype I]
    {α β γ : I → M} (D : ∀ i, Data 29 G ξ (α i) (β i) (γ i)) (a : I → ZMod 29)
    (hξ : IsPrimitiveRoot ξ 29) (fix : ∀ g : Gal(M/L), g ξ = ξ)
    (hT : Law T) (hη : Law η)
    (boundary : ∀ g t, ∑ i, a i * wedge (D i).m (D i).n g t = wedge T η g t)
    (zero : ∀ g, T (ι g) = 0) {t : G} (one : T t = 1)
    (conj : ∀ g, ι (conjugate ex g) = t⁻¹ * ι g * t)
    (hs : S ξ = ξ) {y : Lˣ} (hy : Represents ξ (fun g => η (ι g)) y) :
    ∃ x : Lˣ, Represents ξ (fun g => -sum D a (ι g)) x ∧
      act τ (powerClass 29 x) / powerClass 29 x = powerClass 29 y :=
  construct ι ex hξ fix hT hη (defect D a boundary) zero one conj hs hy

#print axioms defect
#print axioms construct
#print axioms weighted_class
end
end Proofs.Beal.VariableSplitSymbolRestriction
