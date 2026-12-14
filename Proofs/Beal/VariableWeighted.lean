module

public import Proofs.Beal.VariableSampleMark
public import Proofs.Beal.VariableReverse
import Mathlib.Tactic

/-! # A multiset realizing signed moments

The mark of q copies of a sample is the negative of its moment vector.
At level m take q^m copies. Opposite parameters change both the sign
of the vector and the class, so an arbitrary integer weight can be
realized by a multiset with nonnegative multiplicities.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp
open Polynomial
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {R K M : Type*} [CommRing R] [Field K] [CommGroup M]
variable {π : R →+* K} {q g m : ℕ} {x d t t₀ r : R} {f : R → M}

private def Realized (π : R →+* K) (q g m : ℕ) (x d : R) (f : R → M)
    (v : ℕ → K) (u : M) : Prop :=
  ∃ s : Multiset R, Marked π q (radicand q x d) (factors s) s.card m (mark g v) ∧
    (s.map f).prod = u

private theorem realized_zero : Realized π q g m x d f 0 1 := by
  refine ⟨0, ?_, by simp⟩
  simp only [factors, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero,
    show mark g (0 : ℕ → K) = 0 from mark_zero]
  exact Marked.exact (Q:=0) ⟨by simpa using fits_const (1:R),fits_zero _ _⟩ rfl

private theorem Realized.add {v v' : ℕ → K} {u u' : M}
    (a : Realized π q g m x d f v u) (b : Realized π q g m x d f v' u')
    (hπ : (q:K)=0) (hm : 1 ≤ m) : Realized π q g m x d f (v+v') (u*u') := by
  obtain ⟨s,hs,rfl⟩ := a
  obtain ⟨s',hs',rfl⟩ := b
  refine ⟨s+s', ?_, by simp⟩
  rw [factors_add, Multiset.card_add, show mark g (v+v') = _ from mark_add v v']
  exact hs.mul hπ hs' (radicand_fits q x d) hm

private theorem Realized.repeat {v : ℕ → K} {u : M} (a : Realized π q g m x d f v u)
    (hπ : (q:K)=0) (hm : 1 ≤ m) (n : ℕ) : Realized π q g m x d f (n • v) (u^n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact realized_zero
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.add a hπ hm

theorem coordinate_neg (hq : Odd q) (g : ℕ) (z u : K) :
    coordinate q g z (-u) = -coordinate q g z u := by
  funext j
  rw [Pi.neg_apply, coordinate, coordinate, hq.neg_pow,
    (show Odd (2*j+1) from ⟨j,rfl⟩).neg_pow]
  ring

private theorem close_realized (hg : 2*g+1=q) (hgpos : 0<g) (hπ : (q:K)=0)
    (hzero : f 0 = 1) (hneg : ∀ t, f (-t) = (f t)⁻¹)
    (hm : 1 ≤ m) (diff : t-t₀ = (q:R)^m*r) :
    Realized π q g m x d f (fun j => -(π r * π t₀^(2*j))) (f t/f t₀) := by
  let s := Multiset.replicate (2*g) (0:R) + Multiset.replicate 1 t + Multiset.replicate 1 (-t₀)
  refine ⟨s,?_,?_⟩
  · have card : s.card = 2*g+2 := by simp only [s,Multiset.card_add,Multiset.card_replicate]
    rw [card, mark_neg]
    dsimp only [s]
    rw [factors_add, factors_add, factors_repeat, factors_repeat, factors_repeat,
      map_zero, sub_zero, pow_one, pow_one, map_neg, sub_neg_eq_add]
    exact close_pair hg hgpos hπ hm diff
  · simp [s, hzero, hneg, div_eq_mul_inv]

variable [IsDomain R] [CharZero R] [Fact q.Prime] [CharP K q]

private theorem sample_power (hg : 2*g+1=q) (hgpos : 0<g) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (hd : (q:R) ∣ x^q+d)
    (hzero : f 0 = 1) (hm : 1 ≤ m) (t : R) :
    Realized π q g m x d f (-coordinate q g (π x) (π t)) (f t ^ (q^m:ℕ)) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have base := sample hg hgpos surj ker hd t
  have odd : Odd q := ⟨g,hg.symm⟩
  have p := base.iterate (CharP.cast_eq_zero K q) odd (radicand_fits q x d) (by decide) a
  let s := Multiset.replicate (2*g*q^a) (0:R) + Multiset.replicate (q^(a+1)) t
  refine ⟨s,?_,?_⟩
  · have card : s.card = (2*g+q)*q^a := by
      simp only [s, Multiset.card_add, Multiset.card_replicate, pow_succ]
      ring
    rw [card, show mark g (-coordinate q g (π x) (π t)) = _ from mark_neg _]
    dsimp only [s]
    rw [factors_add, factors_repeat, factors_repeat, map_zero, sub_zero, pow_succ' q a,
      pow_mul, pow_mul (X-C t), ← mul_pow]
    rw [Nat.add_comm 1 a] at p
    exact p
  · simp [s,hzero]

private theorem weighted (hg : 2*g+1=q) (hgpos : 0<g) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (hd : (q:R) ∣ x^q+d)
    (hzero : f 0 = 1) (hneg : ∀ t, f (-t) = (f t)⁻¹)
    (hm : 1 ≤ m) (t : R) (n : ℤ) :
    Realized π q g m x d f (n • coordinate q g (π x) (π t)) (((f t)^n)^(q^m:ℕ))⁻¹ := by
  have hπ := CharP.cast_eq_zero K q
  cases n with
  | ofNat n =>
    have h := sample_power hg hgpos surj ker hd hzero hm (-t)
    rw [map_neg, coordinate_neg (show Odd q from ⟨g,hg.symm⟩), neg_neg, hneg, inv_pow] at h
    have p := h.repeat hπ hm n
    rw [inv_pow, pow_right_comm] at p
    simpa using p
  | negSucc n =>
    have p := (sample_power hg hgpos surj ker hd hzero hm t).repeat hπ hm (n+1)
    rw [pow_right_comm] at p
    rw [show Int.negSucc n = -((n+1:ℕ):ℤ) from rfl, neg_smul, zpow_neg, inv_pow, inv_inv, zpow_natCast]
    simpa using p

variable {I : Type*}

private theorem weighted_sum (hg : 2*g+1=q) (hgpos : 0<g) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (hd : (q:R) ∣ x^q+d)
    (hzero : f 0 = 1) (hneg : ∀ t, f (-t) = (f t)⁻¹)
    (v : I → R) (w : I → ℤ) (hm : 1 ≤ m) (J : Finset I) :
    Realized π q g m x d f (∑ i ∈ J, w i • coordinate q g (π x) (π (v i)))
      (((∏ i ∈ J, f (v i) ^ w i)^(q^m:ℕ))⁻¹) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using (realized_zero (π:=π) (q:=q) (g:=g) (m:=m) (x:=x) (d:=d) (f:=f))
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, mul_pow, mul_inv]
    exact (weighted hg hgpos surj ker hd hzero hneg hm _ _).add ih (CharP.cast_eq_zero K q) hm

/-- The prescribed moments cancel the close-pair mark. The multiset records
the quotient in any commutative group where opposite parameters are inverses. -/
theorem vanishing_multiset [Fintype I] (hg : 2*g+1=q) (hgpos : 0<g)
    (surj : Function.Surjective π) (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (hd : (q:R) ∣ x^q+d)
    (hzero : f 0 = 1) (hneg : ∀ t, f (-t) = (f t)⁻¹)
    (v : I → R) (w : I → ℤ) (hm : 1 ≤ m) (diff : t-t₀ = (q:R)^m*r)
    (mom : ∀ j < g, ∑ i, w i • coordinate q g (π x) (π (v i)) j = π r * π t₀^(2*j)) :
    ∃ s : Multiset R, Marked π q (radicand q x d) (factors s) s.card m 0 ∧
      (s.map f).prod = (f t/f t₀) / (∏ i, f (v i)^w i)^(q^m:ℕ) := by
  have a := close_realized (π:=π) (x:=x) (d:=d) hg hgpos (CharP.cast_eq_zero K q) hzero hneg hm diff
  have b := weighted_sum hg hgpos surj ker hd hzero hneg v w hm Finset.univ
  obtain ⟨s,p,h⟩ := a.add b (CharP.cast_eq_zero K q) hm
  refine ⟨s,?_, by rw [div_eq_mul_inv _ ((∏ i, f (v i)^w i)^(q^m:ℕ))]; exact h⟩
  suffices eq : mark g ((fun j => -(π r * π t₀^(2*j))) +
      ∑ i, w i • coordinate q g (π x) (π (v i))) = 0 by rw [eq] at p; exact p
  refine (mark_ext (w:=fun _ => 0) ?_).trans mark_zero
  intro j hj
  rw [Pi.add_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, mom j hj, neg_add_cancel]

#print axioms coordinate_neg
#print axioms vanishing_multiset
end
end Proofs.Beal.VariableCusp
