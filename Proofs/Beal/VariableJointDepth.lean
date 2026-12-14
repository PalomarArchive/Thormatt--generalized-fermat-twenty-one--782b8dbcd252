module

public import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic

/-! # Synchronizing powers across localizations

Each component divides the image of the same global class. Even when
the depths differ, a component of minimum depth keeps its original
character while all other components descend to that common depth.
-/

@[expose] public section
namespace Proofs.Beal.VariableJointDepth

variable {ι : Type*} [Nonempty ι] {G : ι → Type*} [∀ i, Monoid (G i)]

theorem synchronize (q : ℕ) (D : ∀ i, G i) (test : ∀ i, G i → Prop)
    (localDiv : ∀ i, ∃ (m : ℕ) (u : G i), D i = u^(q^m : ℕ) ∧ test i u) :
    ∃ (m : ℕ) (Q : ∀ i, G i) (a : ι), (∀ i, D i = Q i ^ (q^m : ℕ)) ∧ test a (Q a) := by
  classical
  choose m u spec using localDiv
  have h : ∃ n : ℕ, ∃ i, m i = n := ⟨_, Classical.arbitrary ι, rfl⟩
  obtain ⟨a,ha⟩ := Nat.find_spec h
  have le (i : ι) : m a ≤ m i := ha ▸ Nat.find_min' h (show ∃ j, m j = m i from ⟨i,rfl⟩)
  refine ⟨m a, fun i => u i ^ (q^(m i-m a) : ℕ), a, ?_, ?_⟩
  · intro i
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (le i), (spec i).1]
  · simpa only [Nat.sub_self, pow_zero, pow_one] using (spec a).2

#print axioms synchronize
end Proofs.Beal.VariableJointDepth
