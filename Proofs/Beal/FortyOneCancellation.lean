module

public import Proofs.Beal.FortyOneCuspNorm
public import Proofs.Beal.FortyOneCuspPrincipal
import Mathlib.Tactic

/-! # Removing opposite parameters and infinity from a cusp factorization

If a parameter also annihilates the opposite sign, its negative occurs
in the multiset. Removing the pair leaves a factorization of smaller
degree and preserves the divisor class. The remaining norm gives the
entire divisor with multiplicities.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneCusp

open Polynomial FortyOneWitt
open FortyOneCharacter (Branch)
open FortyOneWittPoints (S S_spec)
open FortyOneDiskClass (disk disk_zero disk_neg)
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

private theorem factors_root_iff (s : Multiset Param) (t : Param) :
    (factors s).eval t.val = 0 ↔ t ∈ s := by
  induction s using Multiset.induction_on with
  | empty => simp [factors]
  | cons u s ih =>
    rw [factors_cons,eval_mul,eval_sub,eval_C,eval_X,mul_eq_zero,sub_eq_zero,
      ih, Multiset.mem_cons, Subtype.val_inj]

private theorem Fits.at_neg {P : W[X]} {n a : ℕ} (sh : Fits n a P) (t : W) :
    P.eval (-t) = (-1)^(n+a)*P.eval t := by
  rw [eval_eq_sum,eval_eq_sum,Polynomial.sum,Polynomial.sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he : i%2 = (n+a)%2 := by
    have := sh i (mem_support_iff.mp hi)
    omega
  have sign : (-1:W)^i = (-1)^(n+a) := by
    rw [neg_one_pow_eq_pow_mod_two, he, ← neg_one_pow_eq_pow_mod_two]
  rw [neg_pow,sign]
  ring

private theorem opposite_mem {b : Branch} {s : Multiset Param} {P Q : W[X]}
    (sh : Shape s.card P Q) (e : Exact (poly b) (factors s) P Q)
    (t : Param) (h : P.eval t.val - S b t.val * Q.eval t.val = 0) :
    opposite t ∈ s := by
  rw [← factors_root_iff]
  have sq : (S b t.val)^2 = (poly b).eval (-t.val) := by
    rw [(S_spec b _).1]
    simp only [poly,eval_add,eval_pow,eval_one,eval_mul,eval_C,eval_X,neg_sq,
      (by decide : Even 14).neg_pow]
    rfl
  apply (e.eval_iff sq (S_spec b _).2).mpr
  rw [sh.1.at_neg,sh.2.at_neg,Nat.add_zero,pow_add,
    show (-1:W)^7 = -1 from (by decide : Odd 7).neg_one_pow]
  linear_combination (-1)^s.card*h

private theorem remove_zero (b : Branch) (s : Multiset Param) (t : Param)
    (ht : t.val = 0) : classes b (t ::ₘ s) = classes b s := by
  have hz : t = center 0 := Subtype.ext (ht.trans (Nat.cast_zero.symm))
  rw [classes_cons,hz]
  have h0 : disk b (center 0).val (center 0).property = 1 := by
    simp only [center,Nat.cast_zero]
    exact disk_zero b
  rw [h0,one_mul]

private theorem remove_pair (b : Branch) (s : Multiset Param) (t : Param) :
    classes b (t ::ₘ opposite t ::ₘ s) = classes b s := by
  rw [classes_cons,classes_cons,
    show disk b (opposite t).val (opposite t).property =
      (disk b t.val t.property)⁻¹ from disk_neg b t.val t.property,mul_inv_cancel_left]

/-- Exact polynomial approximation at all precisions implies principality
for an arbitrary finite multiset of fixed parameters. -/
theorem exact_principal (b : Branch) (s : Multiset Param) (P Q : W[X])
    (sh : Shape s.card P Q) (fp : frob P = P) (fq : frob Q = Q)
    (e : Exact (poly b) (factors s) P Q) : classes b s = 1 := by
  induction s using Multiset.strongInductionOn generalizing P Q with
  | _ s ih =>
    by_cases nz : ∀ t ∈ s, t.val ≠ 0
    · by_cases free : ∀ t ∈ s, P.eval t.val - S b t.val * Q.eval t.val ≠ 0
      · exact residual_principal b s P Q sh fp fq nz
          (e.norm sh (factors_monic s) (factors_degree s) (poly_even b) (poly_fits b).degree)
          free
      push Not at free
      obtain ⟨t,ht,h⟩ := free
      have hm := opposite_mem sh e t h
      have hn := nz t ht
      have ne : opposite t ≠ t := by
        intro he
        exact hn (CharZero.neg_eq_self_iff.mp (congrArg Subtype.val he))
      obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ht
      obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp hm).resolve_left ne)
      rw [remove_pair]
      rw [Multiset.card_cons,Multiset.card_cons] at sh
      rw [factors_cons,factors_cons,show (opposite t).val = -t.val from rfl,
        map_neg,sub_neg_eq_add,← mul_assoc] at e
      obtain ⟨P',Q',p,q,f,hf⟩ := e.cancel_pair sh hn
      have mon : (X^2-C (t.val^2)).Monic := monic_X_pow_sub_C _ (by decide)
      have fixed : frob (X^2-C (t.val^2)) = X^2-C (t.val^2) := by
        rw [map_sub,map_pow,frob_X,frob_C,map_pow,t.property]
      exact ih s ((Multiset.lt_cons_self s _).trans (Multiset.lt_cons_self _ _))
        P' Q' hf (frob_quotient mon fixed fp p) (frob_quotient mon fixed fq q) f
    · push Not at nz
      obtain ⟨t,ht,h⟩ := nz
      obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem ht
      rw [remove_zero b s t h]
      rw [Multiset.card_cons] at sh
      rw [factors_cons,h,map_zero,sub_zero] at e
      obtain ⟨P',Q',p,q,f,hf⟩ := e.cancel_zero sh
      exact ih s (Multiset.lt_cons_self s t) P' Q' hf
        (frob_quotient monic_X frob_X fp p) (frob_quotient monic_X frob_X fq q) f

#print axioms exact_principal

end
end Proofs.Beal.FortyOneCusp
