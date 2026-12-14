module

public import Proofs.Beal.VariableReverse
public import Proofs.Beal.VariablePoint
import Mathlib.Tactic

/-! # The point-class relation from exact approximation

The zero parameter gives the trivial class, and opposite nonzero
parameters give inverse classes. After removing those terms, the
conjugate polynomial is nonzero at every remaining parameter, so the
split norm gives a principal divisor with the full multiplicities.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp

open Polynomial
open VariableCover (Cover pointIdealClass point_inverse principal)
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

variable {R k : Type*} [CommRing R] [Field k] {ι : R →+* k} {x d : R}
variable {q : ℕ} {S : R → R}

section Point
variable [NeZero q] [IsDedekindDomain (Cover q (ι d))]

/-- The class of a parameter on the branch with ordinate S(t)/t^q.
At t = 0 the corresponding point is at infinity. -/
def pointClass (hι : Function.Injective ι)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (t : R) :
    ClassGroup (Cover q (ι d)) := by
  classical
  exact if ht : t ≠ 0 then
    pointIdealClass (pointX ι x t) (pointY q ι S t) (point_curve hι hs ht) else 1

@[simp] theorem pointClass_zero (hι : Function.Injective ι)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) :
    pointClass hι hs 0 = 1 := by simp [pointClass]

theorem pointClass_of_ne (hι : Function.Injective ι)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) {t : R} (ht : t ≠ 0) :
    pointClass hι hs t =
      pointIdealClass (pointX ι x t) (pointY q ι S t) (point_curve hι hs ht) := by
  simp [pointClass,ht]

private theorem point_congr {a b a' b' : k} (h : a^q = b^2-ι d) (h' : a'^q = b'^2-ι d)
    (ha : a=a') (hb : b=b') : pointIdealClass a b h = pointIdealClass a' b' h' := by
  subst a' b'
  rfl

end Point

private theorem factors_root_iff [IsDomain R] (s : Multiset R) (t : R) :
    (factors s).eval t = 0 ↔ t ∈ s := by
  induction s using Multiset.induction_on with
  | empty => simp [factors]
  | cons u s ih =>
    rw [factors_cons, eval_mul, eval_sub, eval_C, eval_X, mul_eq_zero, sub_eq_zero,
      ih, Multiset.mem_cons]

private theorem Fits.at_neg {P : R[X]} {n a : ℕ} (sh : Fits n a P) (t : R) :
    P.eval (-t) = (-1)^(n+a)*P.eval t := by
  rw [eval_eq_sum,eval_eq_sum,Polynomial.sum,Polynomial.sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he : i%2 = (n+a)%2 := by
    have := sh i (mem_support_iff.mp hi)
    omega
  have sign : (-1:R)^i = (-1)^(n+a) := by
    rw [neg_one_pow_eq_pow_mod_two, he, ← neg_one_pow_eq_pow_mod_two]
  rw [neg_pow,sign]
  ring

variable [IsDomain R] [IsAdicComplete (Ideal.span {(q:R)}) R]

theorem pointY_ne_zero (hι : Function.Injective ι) (hr : ∀ t, (q:R) ∣ S t - 1)
    {t : R} (ht : t ≠ 0) : pointY q ι S t ≠ 0 := by
  have hu : IsUnit (S t) := Ideal.isUnit_of_sub_one_mem_jacobson _
    (IsAdicComplete.le_jacobson (Ideal.span {(q:R)}) (Ideal.mem_span_singleton.mpr (hr t)))
  exact div_ne_zero ((map_ne_zero_iff ι hι).mpr hu.ne_zero)
    (pow_ne_zero _ ((map_ne_zero_iff ι hι).mpr ht))

variable [Fact (Odd q)]

theorem root_even (hs : ∀ t, (S t)^2 = (radicand q x d).eval t)
    (hr : ∀ t, (q:R) ∣ S t - 1) (t : R) : S (-t) = S t := by
  have sq : (S (-t))^2 = (S t)^2 := by
    rw [hs, hs]
    simpa only [eval_comp, eval_neg, eval_X] using
      congrArg (fun p : R[X] => p.eval t) (radicand_even q x d)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
  · exact h
  exfalso
  have h₂ : (q:R) ∣ (2:R) := by
    rw [show (2:R) = -((S (-t)-1)+(S t-1)) by rw [h]; ring]
    exact dvd_neg.mpr (dvd_add (hr _) (hr _))
  obtain ⟨m,hm⟩ := (Fact.out : Odd q)
  have e : (q:R) = 2*(m:R)+1 := by rw [hm]; push_cast; rfl
  obtain ⟨c,hc⟩ := h₂
  have h₁ : (q:R) ∣ (1:R) := ⟨1-c*m, by linear_combination -e - m*hc⟩
  exact one_ne_zero (separated (q:=q) fun i => by
    simpa only [one_pow] using pow_dvd_pow_of_dvd h₁ (i+1))

private theorem opposite_mem {s : Multiset R} {P Q : R[X]}
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1)
    (sh : Shape q s.card P Q) (e : Exact q (radicand q x d) (factors s) P Q)
    (t : R) (h : P.eval t - S t * Q.eval t = 0) : -t ∈ s := by
  rw [← factors_root_iff]
  have hq : Odd q := Fact.out
  apply (e.eval_iff hq (hs (-t)) (hr (-t))).mpr
  rw [root_even hs hr, sh.1.at_neg, sh.2.at_neg, Nat.add_zero, pow_add,
    show (-1:R)^q = -1 from hq.neg_one_pow]
  linear_combination (-1)^s.card*h

variable [CharZero k] [NeZero q] [IsDedekindDomain (Cover q (ι d))]

theorem pointClass_neg (hι : Function.Injective ι)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1) (t : R) :
    pointClass hι hs (-t) = (pointClass hι hs t)⁻¹ := by
  by_cases ht : t = 0
  · simp [ht]
  have hq : Odd q := Fact.out
  rw [pointClass_of_ne hι hs (neg_ne_zero.mpr ht), pointClass_of_ne hι hs ht]
  refine Eq.trans ?_ (point_inverse _ _ (point_curve hι hs ht) (pointY_ne_zero hι hr ht))
  apply point_congr
  · simp [pointX]
  · rw [pointY, pointY, root_even hs hr, map_neg, hq.neg_pow, div_neg]

variable [CharZero R]

omit [Fact (Odd q)] in
private theorem residual_principal (hι : Function.Injective ι)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1)
    {s : Multiset R} {P Q : R[X]} (sh : Shape q s.card P Q) (nz : ∀ t ∈ s, t ≠ 0)
    (fac : ∃ u : R, IsUnit u ∧ P^2-radicand q x d*Q^2 = C u * factors s * (factors s).comp (-X))
    (free : ∀ t ∈ s, P.eval t - S t * Q.eval t ≠ 0) :
    (s.map (pointClass hι hs)).prod = 1 := by
  obtain ⟨A,B,v,hv,norm,nonzero⟩ := reverse_norm hι sh nz fac free
  let a (t : {t // t ∈ s}) := pointX ι x t.val
  let b (t : {t // t ∈ s}) := pointY q ι S t.val
  have curve (t : {t // t ∈ s}) : (a t)^q = (b t)^2 - ι d :=
    point_curve hι hs (nz _ t.property)
  have nc (t : {t // t ∈ s}) (_ : t ∈ s.attach) : b t ≠ 0 :=
    pointY_ne_zero hι hr (nz _ t.property)
  have free' (t : {t // t ∈ s}) (_ : t ∈ s.attach) :
      A.eval (a t) - b t * B.eval (a t) ≠ 0 := nonzero _ t.property
  have prod : (s.attach.map fun i => X-C (a i)).prod =
      (s.map fun t => X-C (pointX ι x t)).prod :=
    congrArg Multiset.prod (Multiset.attach_map_val' s (fun t => X-C (pointX ι x t)))
  have h := principal s.attach a b curve nc A B hv (by rw [prod]; exact norm) free'
  rw [← Multiset.attach_map_val' s (pointClass hι hs)]
  refine Eq.trans ?_ h
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro t _
  exact pointClass_of_ne hι hs (nz _ t.property)

/-- An exact factorization for a multiset of parameters implies that the
product of their point classes is trivial. No distinctness is required. -/
theorem principal_of_exact (hι : Function.Injective ι)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1)
    {s : Multiset R} {P Q : R[X]} (sh : Shape q s.card P Q)
    (e : Exact q (radicand q x d) (factors s) P Q) :
    (s.map (pointClass hι hs)).prod = 1 := by
  have hq : Odd q := Fact.out
  induction s using Multiset.strongInductionOn generalizing P Q with
  | _ s ih =>
    by_cases nz : ∀ t ∈ s, t ≠ 0
    · by_cases free : ∀ t ∈ s, P.eval t - S t * Q.eval t ≠ 0
      · exact residual_principal hι hs hr sh nz
          (e.norm hq sh (factors_monic s) (factors_degree s) (radicand_even q x d)
            (radicand_fits q x d).degree) free
      push Not at free
      obtain ⟨t,ht,h⟩ := free
      have hm := opposite_mem hs hr sh e t h
      have hn := nz t ht
      have ne : -t ≠ t := fun he => hn (CharZero.neg_eq_self_iff.mp he)
      obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ht
      obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp hm).resolve_left ne)
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
        pointClass_neg hι hs hr, mul_inv_cancel_left]
      rw [Multiset.card_cons, Multiset.card_cons] at sh
      rw [factors_cons, factors_cons, map_neg, sub_neg_eq_add, ← mul_assoc] at e
      obtain ⟨_,_,_,_,f,hf⟩ := e.cancel_pair hq sh hn
      exact ih s ((Multiset.lt_cons_self s _).trans (Multiset.lt_cons_self _ _)) hf f
    · push Not at nz
      obtain ⟨t,ht,rfl⟩ := nz
      obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem ht
      rw [Multiset.map_cons, Multiset.prod_cons, pointClass_zero, one_mul]
      rw [Multiset.card_cons] at sh
      rw [factors_cons, map_zero, sub_zero] at e
      obtain ⟨_,_,_,_,f,hf⟩ := e.cancel_zero hq sh
      exact ih s (Multiset.lt_cons_self s 0) hf f

#print axioms pointClass_neg
#print axioms principal_of_exact

end
end Proofs.Beal.VariableCusp
