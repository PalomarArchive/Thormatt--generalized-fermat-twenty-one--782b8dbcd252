module

public import Proofs.Beal.VariableSplitWittIntegral
public import Proofs.Beal.VariableSplitWittCongruence
import Mathlib.Tactic

/-! # Invisibility from the six Witt embeddings at 29 -/

@[expose] public section
namespace Proofs.Beal.VariableSplitWittInvisible
open VariableR203OrbitUnits VariableR203Invisible VariableSplitWittIntegral
open VariableCover VariableLocalization VariableAmbient
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

variable {L : Type*} [Field L] [Finite L] [CharP L 29]

/-- An integral element which is a 29th power under each embedding is
congruent to its own 29th power in the global ring of integers. -/
theorem congruence (x : O) (h : ∀ a : ℕ, 1 ≤ a → a ≤ 6 →
    ∃ f : E →+* T 29 L, f generator = Z 29 ((7:L)^a) * (ξ 29 L)^25 ∧
      ∃ y : T 29 L, f (x:E) = y^29) : (29:O) ∣ x - x^29 := by
  apply VariableSplitWittCongruence.divides (L:=L)
  intro a ha hb
  obtain ⟨f,hg,y,hy⟩ := h a ha hb
  exact ⟨red f,red_gen f hg,congruent f hy⟩

/-- Killing a power class in each of the six Witt fields gives the
global congruence for all integral representatives of its powers. -/
theorem invisible {c : PowerClasses 29 E} (h : ∀ a : ℕ, 1 ≤ a → a ≤ 6 →
    ∃ f : E →+* T 29 L, f generator = Z 29 ((7:L)^a) * (ξ 29 L)^25 ∧
      powerMap 29 f c = 1) : Invisible c := by
  intro k x u hu hc
  refine ⟨x,congruence (L:=L) x ?_⟩
  intro a ha hb
  obtain ⟨f,hg,hf⟩ := h a ha hb
  have root : powerClass 29 (Units.map f.toMonoidHom u) = 1 := by
    change powerMap 29 f (powerClass 29 u) = 1
    rw [hc,map_pow,hf,one_pow]
  obtain ⟨y,hy⟩ := (VariableDetection.trivial_iff 29 _).mp root
  change f (u:E) = _ at hy
  rw [hu] at hy
  exact ⟨f,hg,y,hy⟩

#print axioms congruence
#print axioms invisible

end
end Proofs.Beal.VariableSplitWittInvisible
