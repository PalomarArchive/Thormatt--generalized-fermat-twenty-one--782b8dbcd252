module

public import Proofs.Beal.FortyOneFinalStep
public import Proofs.Beal.FortyOneParameters
public import Proofs.Beal.FortyOneMarks
public import Proofs.Beal.FortyOnePrecision
import Mathlib.Tactic

/-! # A multiset with vanishing mark and prescribed class

Seven copies of a sample contribute the negative of its three moments.
Taking further seventh powers preserves that mark. For a positive
weight use the opposite parameter, so the resulting class divides the
class of the close pair. Zero parameters supply the required padding.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneCusp
open Polynomial FortyOneWitt
open FortyOneFields (integerFrob)
open FortyOneCharacter (Branch)
open FortyOneCurves (Local)
open FortyOneWittPoints (origin beta parameter parameter_fixed)
open FortyOneDiskClass (disk samples)
open FortyOneFinalStep (Moments)
open FortyOneSamples (Index)
open FortyOneMarks (mark)
noncomputable section
set_option maxRecDepth 6000

private def Realized (b : Branch) (m : ℕ) (x y z : K) (q : Local b) : Prop :=
  ∃ s : Multiset Param, Marked (poly b) (factors s) s.card m (mark x y z) ∧ classes b s = q

private theorem empty (b : Branch) (m : ℕ) : Realized b m 0 0 0 1 := by
  refine ⟨0, ?_, by simp [classes]⟩
  simp only [factors, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, mark,
    map_zero, zero_mul, zero_add]
  exact Marked.exact (Q:=0) ⟨by simpa using fits_const (1:W),fits_zero _ _⟩ rfl

private theorem Realized.add {b : Branch} {m : ℕ} {x y z x' y' z' : K} {q q' : Local b}
    (h : Realized b m x y z q) (h' : Realized b m x' y' z' q') (hm : 1 ≤ m) :
    Realized b m (x+x') (y+y') (z+z') (q*q') := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨u,hu,rfl⟩ := h'
  refine ⟨s+u,?_,classes_add ..⟩
  have H : mark (x+x') (y+y') (z+z') = mark x y z + mark x' y' z' := by
    simp only [mark, map_add]
    ring
  rw [factors_add, Multiset.card_add, H]
  exact hs.mul hu (poly_fits b) hm

private theorem Realized.repeat {b : Branch} {m : ℕ} {x y z : K} {q : Local b}
    (h : Realized b m x y z q) (hm : 1 ≤ m) (k : ℕ) :
    Realized b m (k*x) (k*y) (k*z) (q^k) := by
  induction k with
  | zero => simpa only [Nat.cast_zero, zero_mul, pow_zero] using empty b m
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul, add_mul, one_mul, pow_succ]
    exact ih.add h hm

private def first (b : Branch) (t : W) : K :=
  residue t + residue (origin b)^3 * residue t^7
private def third (b : Branch) (t : W) : K :=
  5 * (residue t^3 - residue (origin b)^2 * residue t^7)
private def fifth (b : Branch) (t : W) : K :=
  3 * (residue t^5 + residue (origin b) * residue t^7)

private theorem seven_power (b : Branch) (t : W) (ht : integerFrob t = t)
    {m : ℕ} (hm : 1 ≤ m) :
    Realized b m (-first b t) (-third b t) (-fifth b t) (disk b t ht ^ (7^m:ℕ)) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  obtain ⟨h,hh⟩ := FortyOneWittPoints.origin_congruent b
  have base := FortyOneMarks.seven (origin b) (beta b ^ 2) h hh.symm t
  have p := base.iterate (poly_fits b) (by decide) a
  let s := Multiset.replicate (6*7^a) (center 0) +
    Multiset.replicate (7^(a+1)) (⟨t,ht⟩ : Param)
  refine ⟨s,?_,?_⟩
  · have neg : mark (-first b t) (-third b t) (-fifth b t) =
        -mark (first b t) (third b t) (fifth b t) := by
      simp only [mark, map_neg]
      ring
    have card : s.card = 13*7^a := by
      simp only [s, Multiset.card_add, Multiset.card_replicate, pow_succ]
      ring
    rw [card, neg]
    dsimp only [s]
    rw [factors_add, factors_repeat, factors_repeat, show (center 0).val = 0 from Nat.cast_zero,
      map_zero, sub_zero, pow_succ' 7 a, pow_mul, pow_mul, ← mul_pow]
    rw [Nat.add_comm 1 a] at p
    exact p
  · dsimp only [s]
    rw [classes_add, classes_repeat, classes_repeat]
    have hz : disk b (center 0).val (center 0).property = 1 := by
      simp [FortyOneDiskClass.disk, center]
    rw [hz, one_pow, one_mul]

private theorem weighted (b : Branch) (t : W) (ht : integerFrob t = t)
    {m : ℕ} (hm : 1 ≤ m) (k : ℤ) :
    Realized b m (k*first b t) (k*third b t) (k*fifth b t)
      (((disk b t ht)^k)^(7^m:ℕ))⁻¹ := by
  cases k with
  | ofNat k =>
    have h := seven_power b (-t) (FortyOneDiskClass.neg_fixed ht) hm
    have h₁ : -first b (-t) = first b t := by rw [first,first,map_neg]; ring
    have h₃ : -third b (-t) = third b t := by rw [third,third,map_neg]; ring
    have h₅ : -fifth b (-t) = fifth b t := by rw [fifth,fifth,map_neg]; ring
    rw [h₁,h₃,h₅,FortyOneDiskClass.disk_neg, inv_pow] at h
    have hk := h.repeat hm k
    rw [inv_pow, pow_right_comm] at hk
    simpa using hk
  | negSucc k =>
    have hk := (seven_power b t ht hm).repeat hm (k+1)
    rw [pow_right_comm] at hk
    simpa only [Int.cast_negSucc, neg_mul, mul_neg, zpow_negSucc, inv_pow, inv_inv] using hk

private theorem weighted_sum (b : Branch) (n : Index → ℤ) {m : ℕ} (hm : 1 ≤ m)
    (I : Finset Index) :
    Realized b m (∑ i ∈ I, n i * first b (parameter b i))
      (∑ i ∈ I, n i * third b (parameter b i))
      (∑ i ∈ I, n i * fifth b (parameter b i))
      (((∏ i ∈ I, disk b (parameter b i) (parameter_fixed b i) ^ n i)^(7^m:ℕ))⁻¹) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using empty b m
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,
      Finset.prod_insert hi, mul_pow, mul_inv]
    exact (weighted b _ (parameter_fixed b i) hm (n i)).add ih hm

private theorem close (b : Branch) (t t₀ r : W) (ht : integerFrob t = t)
    (ht₀ : integerFrob t₀ = t₀) {m : ℕ} (hm : 1 ≤ m) (diff : t-t₀ = 7^m*r) :
    ∃ s : Multiset Param, Marked (poly b) (factors s) s.card m
      (-mark (residue r) (residue r*residue t₀^2) (residue r*residue t₀^4)) ∧
      classes b s = disk b t ht / disk b t₀ ht₀ := by
  let s := Multiset.replicate 6 (center 0) + Multiset.replicate 1 (⟨t,ht⟩ : Param) +
    Multiset.replicate 1 (opposite ⟨t₀,ht₀⟩)
  refine ⟨s,?_,?_⟩
  · have card : s.card = 8 := by simp only [s,Multiset.card_add,Multiset.card_replicate]
    rw [card]
    dsimp only [s]
    rw [factors_add, factors_add, factors_repeat, factors_repeat, factors_repeat,
      show (center 0).val = 0 from Nat.cast_zero, map_zero, sub_zero, pow_one, pow_one,
      show (opposite ⟨t₀,ht₀⟩).val = -t₀ from rfl, map_neg, sub_neg_eq_add]
    exact FortyOneMarks.close_pair hm diff
  · dsimp only [s]
    rw [classes_add, classes_add, classes_repeat, classes_repeat, classes_repeat, pow_one, pow_one]
    have hz : disk b (center 0).val (center 0).property = 1 := by
      simp [FortyOneDiskClass.disk, center]
    rw [hz, one_pow, one_mul, div_eq_mul_inv, ← FortyOneDiskClass.disk_neg]
    rfl

/-- The close pair and the signed weighted samples have opposite marks.
The multiset retains their exact quotient in the local class group. -/
theorem vanishing_multiset (b : Branch) (t t₀ r : W) (m : ℕ)
    (ht : integerFrob t = t) (ht₀ : integerFrob t₀ = t₀) (n : Index → ℤ)
    (hm : 1 ≤ m) (diff : t-t₀ = 7^m*r) (mom : Moments b t₀ r n) :
    ∃ s : Multiset Param, Marked (poly b) (factors s) s.card m 0 ∧
      classes b s = (disk b t ht / disk b t₀ ht₀) / (samples b n)^(7^m:ℕ) := by
  obtain ⟨s,hs,cs⟩ := close b t t₀ r ht ht₀ hm diff
  obtain ⟨u,hu,cu⟩ := weighted_sum b n hm Finset.univ
  obtain ⟨h₁,h₃,h₅⟩ := mom
  simp only [first, third, fifth, h₁, h₃, h₅] at hu
  refine ⟨s+u,?_,?_⟩
  · have p := hs.mul hu (poly_fits b) hm
    rw [neg_add_cancel] at p
    rw [factors_add, Multiset.card_add]
    exact p
  · rw [classes_add, cs, cu, div_eq_mul_inv _ (samples b n ^ (7^m:ℕ))]
    rfl

#print axioms vanishing_multiset

end
end Proofs.Beal.FortyOneCusp
