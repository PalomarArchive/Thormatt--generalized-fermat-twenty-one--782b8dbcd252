module

public import Proofs.Beal.VariableSplitMulti
import Mathlib.Tactic

/-! # Depth and second-weight tests for several exceptional characters -/

@[expose] public section
namespace Proofs.Beal.VariableSplitWeights
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

/-- If the exceptional Kummer weights are in S, then the putative
even class weights are q-u for u ∈ S. The next weight m-1 must miss
all of them. This definition only checks the arithmetic of the list. -/
def Tests (q : ℕ) (S : Finset ℕ) : Prop :=
  ∀ m ∈ S, 5 ≤ m ∧ m < q-1 ∧ m%2=1 ∧ ∀ u ∈ S, m-1 ≠ q-u

instance (q : ℕ) (S : Finset ℕ) : Decidable (Tests q S) := by
  unfold Tests
  infer_instance

theorem examples : Tests 29 {19} ∧ Tests 43 {7,9} ∧ Tests 113 {65} ∧
    Tests 127 {5,11,17,91} ∧ Tests 211 {81,209} := by decide +kernel

variable {q g n r m : ℕ} [Fact q.Prime] {S : Finset ℕ} (hs : Tests q S)
    (hg : IsPrimitiveRoot (g : ZMod q) (q-1))

include hs in
omit [Fact q.Prime] in
theorem absent (u : ℕ) (hu : u ∈ S) :
    q-u ≠ 0 ∧ q-u ≠ q-3 ∧ ∀ m ∈ S, m-1 ≠ q-u := by
  have := hs u hu
  exact ⟨by omega,by omega,fun m hm => (hs m hm).2.2.2 u hu⟩

include hs hg in
theorem distinct : Set.InjOn (fun m => ((g^m:ℕ):ZMod q)) ↑S := by
  intro i hi j hj e
  simp only [Nat.cast_pow] at e
  exact hg.pow_inj (hs i hi).2.1 (hs j hj).2.1 e

include hs hg in
theorem depth (hm : m ∈ S) (eq : ((g^m:ℕ):ZMod q)*↑(g^n:ℕ)=1)
    (lt : n < (q-1)*r) : (q-1) ∣ m+n ∧ n+m ≤ (q-1)*r := by
  rw [Nat.cast_pow,Nat.cast_pow,←pow_add,hg.pow_eq_one_iff_dvd] at eq
  refine ⟨eq,?_⟩
  obtain ⟨b,e⟩ := eq
  have := (hs m hm).2.1
  rcases le_or_gt b r with h|h
  · have := Nat.mul_le_mul_left (q-1) h
    omega
  · have z := Nat.mul_le_mul_left (q-1) (show r+1 ≤ b from h)
    rw [Nat.mul_succ] at z
    omega

variable {C : Type*} [CommGroup C] (σ : C →* C)
include hs hg in
theorem select (t : ℕ → C) (tor : ∀ m ∈ S, t m ^ q = 1)
    (eig : ∀ m ∈ S, σ (t m) = t m ^ (g^m:ℕ))
    {c : C} (prod : c = ∏ m ∈ S, t m) (act : σ c ^ (g^n:ℕ) = c)
    (lt : n < (q-1)*r) (nz : c ≠ 1) :
    ∃ m ∈ S, c = t m ∧ (q-1) ∣ m+n ∧ n+m ≤ (q-1)*r := by
  obtain ⟨m,hm,hc,eq⟩ := VariableSplitMulti.select σ _ t S (distinct hs hg) tor eig _ prod act nz
  exact ⟨m,hm,hc,depth hs hg hm eq lt⟩

#print axioms examples
#print axioms absent
#print axioms depth
#print axioms select

end
end Proofs.Beal.VariableSplitWeights
