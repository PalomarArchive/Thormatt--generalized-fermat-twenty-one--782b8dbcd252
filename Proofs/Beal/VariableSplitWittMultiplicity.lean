module

public import Proofs.Beal.VariableSplitWittJet
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! # Six roots of multiplicity at least 28 force a polynomial to vanish -/

@[expose] public section
namespace Proofs.Beal.VariableSplitWittMultiplicity
open Polynomial VariableLocalMatrix VariableSplitWittJet
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

variable {L : Type*} [Field L] [CharP L 29]

theorem at_point {p : L[X]} (hp : p ≠ 0) {a : L} (ha : a ≠ 0)
    (e : eval₂ (scalar 29) (point a) p = 0) : 28 ≤ p.rootMultiplicity a := by
  let q := p /ₘ (X - C a) ^ p.rootMultiplicity a
  have hq : q.eval a ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero a hp
  have h : eval₂ (scalar 29) (point a) ((X - C a) ^ p.rootMultiplicity a * q) = 0 := by
    rw [show _ * q = p from pow_mul_divByMonic_rootMultiplicity_eq p a,e]
  rw [eval₂_mul,eval₂_pow,eval₂_sub,eval₂_X,eval₂_C] at h
  exact exact_depth ha ((VariableSplitWittJet.unit hq).mul_left_eq_zero.mp h)

/-- The six powers are distinct. Counting roots with multiplicity gives
a degree of at least 6·28 for every nonzero polynomial passing all tests. -/
theorem vanish {p : L[X]} (deg : p.natDegree < 168) {a : L} (ha : IsPrimitiveRoot a 7)
    (e : ∀ n : ℕ, 1 ≤ n → n ≤ 6 → eval₂ (scalar 29) (point (a^n)) p = 0) : p = 0 := by
  classical
  by_contra hp
  let s := Finset.Icc 1 6 |>.image (fun n : ℕ => a^n)
  have cs : s.card = 6 := by
    have inj : Set.InjOn (fun n : ℕ => a^n) (Finset.Icc 1 6 : Finset ℕ) := by
      intro m hm n hn h
      exact ha.pow_inj (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2) h
    rw [show s = _ from rfl,Finset.card_image_of_injOn inj]
    decide
  have many (b : L) (hb : b ∈ s) : 28 ≤ p.roots.count b := by
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hb
    rw [count_roots]
    exact at_point hp (pow_ne_zero n (ha.ne_zero (by decide)))
      (e n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)
  have sub : s ⊆ p.roots.toFinset := by
    intro b hb
    exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (lt_of_lt_of_le (by decide) (many b hb)))
  apply (not_le_of_gt deg)
  calc
    168 = ∑ _b ∈ s, 28 := by rw [Finset.sum_const,cs]; decide
    _ ≤ ∑ b ∈ s, p.roots.count b := Finset.sum_le_sum many
    _ ≤ ∑ b ∈ p.roots.toFinset, p.roots.count b := Finset.sum_le_sum_of_subset sub
    _ = p.roots.card := Multiset.sum_count_eq_card (fun _ => Multiset.mem_toFinset.mpr)
    _ ≤ p.natDegree := p.card_roots'

#print axioms at_point
#print axioms vanish

end
end Proofs.Beal.VariableSplitWittMultiplicity
