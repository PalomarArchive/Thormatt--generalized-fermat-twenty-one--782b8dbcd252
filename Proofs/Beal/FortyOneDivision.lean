module

public import Proofs.Beal.FortyOneIteration
public import Proofs.Beal.FortyOneMultiset
public import Proofs.Beal.FortyOneCancellation
import Mathlib.Tactic

/-! # Corrected division on the translated 7-adic disk

Adjoin three opposite pairs, each with multiplicity 7^m. Initially
their polynomial is even, hence introduces no error. Keeping one
half fixed and moving the other half gives an exact principal divisor.
The moving half stays in its original three residue classes.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneCusp
open Polynomial FortyOneFields FortyOneWitt
open FortyOneCharacter (Branch)
open FortyOneDiskClass (disk disk_neg correction)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

private def front (s : Multiset Param) (m : ℕ) :=
  s + Multiset.replicate (7^m) (opposite (center 1)) +
    Multiset.replicate (7^m) (opposite (center 2)) +
    Multiset.replicate (7^m) (opposite (center 3))

private def padded (s : Multiset Param) (m : ℕ) (a c e : Param) :=
  front s m + Multiset.replicate (7^m) a + Multiset.replicate (7^m) c +
    Multiset.replicate (7^m) e

private theorem padded_card (s : Multiset Param) (m : ℕ) (a c e : Param) :
    (padded s m a c e).card = s.card + 6*7^m := by
  simp only [padded,front,Multiset.card_add,Multiset.card_replicate]
  omega

private theorem padded_factors (s : Multiset Param) (m : ℕ) (a c e : Param) :
    factors (padded s m a c e) = motion m (factors (front s m)) a.val c.val e.val := by
  simp only [padded,factors_add,factors_repeat,motion,block]

private theorem padded_classes (b : Branch) (s : Multiset Param) (m : ℕ) (a c e : Param) :
    classes b (padded s m a c e) =
      classes b s / (correction b a.val c.val e.val a.property c.property e.property)^(7^m:ℕ) := by
  simp only [padded,front,classes_add,classes_repeat,opposite]
  rw [disk_neg b _ (center 1).property,disk_neg b _ (center 2).property,
    disk_neg b _ (center 3).property]
  simp only [center,Nat.cast_one,Nat.cast_ofNat,correction,div_eq_mul_inv,mul_pow,inv_pow,mul_inv_rev,inv_inv]
  ac_rfl

private def pair (t : W) := (X+C t)*(X-C t)

private theorem fits_pair (t : W) : Fits 2 0 (pair t) := by
  rw [show pair t = X^2+C (-(t^2)) by unfold pair; rw [map_neg,map_pow]; ring]
  exact (fits_pow 2).add ((fits_const _).enlarge (by decide) (by decide))

private theorem initial (b : Branch) (s : Multiset Param) (m : ℕ) (hm : 1 ≤ m)
    (p : Marked (poly b) (factors s) s.card m 0) :
    Marked (poly b) (motion m (factors (front s m)) 1 2 3) (s.card+6*7^m) m 0 := by
  have h : motion m (factors (front s m)) 1 2 3 =
      factors s * (pair 1 * pair 2 * pair 3)^(7^m:ℕ) := by
    simp only [motion,block,front,factors_add,factors_repeat,opposite,center,Nat.cast_one,
      Nat.cast_ofNat,map_neg,sub_neg_eq_add,pair,mul_pow]
    ac_rfl
  have f : Fits 6 0 (pair 1 * pair 2 * pair 3) :=
    ((fits_pair 1).mul (fits_pair 2)).mul (fits_pair 3)
  have q : Marked (poly b) ((pair 1 * pair 2 * pair 3)^(7^m:ℕ)) (6*7^m) m 0 :=
    Marked.exact (Q:=0) ⟨f.pow _,fits_zero _ _⟩ rfl
  rw [h]
  simpa only [add_zero] using p.mul q (poly_fits b) hm

/-- A zero mark at level m is sufficient for division by 7^m,
with a quotient represented by the three correction pairs. -/
theorem corrected (b : Branch) (s : Multiset Param) (m : ℕ) (hm : 1 ≤ m)
    (p : Marked (poly b) (factors s) s.card m 0) :
    ∃ (a c e : W) (ha : integerFrob a = a) (hc : integerFrob c = c) (he : integerFrob e = e),
      residue a = 1 ∧ residue c = 2 ∧ residue e = 3 ∧
      classes b s = (correction b a c e ha hc he)^(7^m:ℕ) := by
  let u := padded s m (center 1) (center 2) (center 3)
  have hu : factors u = motion m (factors (front s m)) 1 2 3 := by
    simpa only [u,center,Nat.cast_one,Nat.cast_ofNat] using
      padded_factors s m (center 1) (center 2) (center 3)
  have mon : (red (motion m (factors (front s m)) 1 2 3)).Monic := by
    rw [← hu]
    exact (factors_monic u).map residue
  have deg : (red (motion m (factors (front s m)) 1 2 3)).natDegree = s.card+6*7^m := by
    rw [← hu]
    exact ((factors_monic u).natDegree_map residue).trans
      ((factors_degree u).trans (padded_card _ _ _ _ _))
  have hn : 6 ≤ s.card+6*7^m := by
    have := Nat.one_le_pow m 7 (by decide)
    omega
  obtain ⟨a,c,e,P,Q,ha,hc,he,ra,rc,re,sh,fp,fq,h⟩ :=
    motion_limit (poly_unit b) (poly_fixed b) (factors_fixed _) hn mon deg (initial b s m hm p)
  refine ⟨a,c,e,ha,hc,he,ra,rc,re,div_eq_one.mp ?_⟩
  rw [← padded_classes b s m ⟨a,ha⟩ ⟨c,hc⟩ ⟨e,he⟩]
  apply exact_principal b _ P Q _ fp fq
  · rw [padded_factors]
    exact h
  · rw [padded_card]
    exact sh

/-- Equality of the three residue moments gives the required local
division for the actual disk classes, with arbitrary integer weights. -/
theorem local_division : FortyOneFinalStep.LocalDivision := by
  intro b t t₀ r m ht ht₀ n hm diff mom
  obtain ⟨s,p,h⟩ := vanishing_multiset b t t₀ r m ht ht₀ n hm diff mom
  obtain ⟨a,c,e,ha,hc,he,ra,rc,re,rel⟩ := corrected b s m hm p
  refine ⟨a,c,e,ha,hc,he,ra,rc,re,?_⟩
  rw [mul_pow,mul_comm]
  exact div_eq_iff_eq_mul.mp (h.symm.trans rel)

#print axioms corrected
#print axioms local_division
end
end Proofs.Beal.FortyOneCusp
