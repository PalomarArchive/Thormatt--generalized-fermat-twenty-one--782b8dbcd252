module

public import Proofs.Beal.VariableSlope
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic

/-! # All folded coefficients of the normalized cross polynomial

For distinct primes p and q, divisibility by Φₚ forces divisibility by
X^p−1 because the cross polynomial also vanishes at 1. Summing each
coefficient class modulo p therefore gives zero. The executable sums
below use both halves of the binomial expansion in any prime order.
-/

@[expose] public section
namespace Proofs.Beal.VariableCrossBuckets
open Polynomial VariableSlope

set_option maxHeartbeats 800000

/-- An executable sum on the initial segment excluding its right endpoint. -/
def sumRange {R : Type*} [AddMonoid R] (f : ℕ → R) : ℕ → R
  | 0 => 0
  | n+1 => sumRange f n + f n

/-- Coefficient of X^i after reducing the normalized cross polynomial
modulo X^p−1. The tests precede the powers so that unused terms are skipped. -/
def bucket (p q : ℕ) (t : ZMod (q^2)) (i : ℕ) : ZMod (q^2) :=
  sumRange (fun k =>
    (if k%p = i then (q.choose k : ZMod (q^2)) * (t^(k+1) - t^(q-k)) else 0) +
    (if (k+q)%p = i then (q.choose k : ZMod (q^2)) * (t^k - t^(q-k+1)) else 0))
    (q+1)

private theorem sumRange_eq {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    sumRange f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, ih, Finset.sum_range_succ]

noncomputable section
variable {R : Type*} [CommRing R] {p q : ℕ}

/-- Linear coefficient functional on polynomials before reduction. -/
private def fold (p i : ℕ) : R[X] →ₗ[R] R :=
  Polynomial.lsum (fun k => if k%p = i then LinearMap.id else 0)

private theorem fold_term (p i k : ℕ) (a : R) :
    fold p i (C a * X^k) = if k%p = i then a else 0 := by
  rw [C_mul_X_pow_eq_monomial]
  change (monomial k a).sum (fun n b =>
    (if n%p = i then (LinearMap.id : R →ₗ[R] R) else 0) b) = _
  rw [sum_monomial_index _ _ (by split <;> simp)]
  split <;> simp

private theorem fold_zero {f : R[X]} (hd : X^p - 1 ∣ f) (i : ℕ) :
    fold p i f = 0 := by
  obtain ⟨g,rfl⟩ := hd
  rw [sub_mul, one_mul, map_sub, sub_eq_zero]
  induction g using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, hf, hg, map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_add, fold_term, fold_term,
      Nat.add_mod_left]

private theorem fold_product (p q i : ℕ) (a b : R) :
    fold p i ((C a + C b * X)^q * (C b + C a * X^q)) =
      ∑ k ∈ Finset.range (q+1),
        ((if k%p = i then (q.choose k : R)*(a^(q-k)*b^k*b) else 0) +
         (if (k+q)%p = i then (q.choose k : R)*(a^(q-k)*b^k*a) else 0)) := by
  rw [add_comm (C a), add_pow, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have eq : (C b * X)^k * C a^(q-k) * (q.choose k : R[X]) * (C b + C a * X^q) =
      C ((q.choose k : R)*(a^(q-k)*b^k*b)) * X^k +
      C ((q.choose k : R)*(a^(q-k)*b^k*a)) * X^(k+q) := by
    simp only [map_mul, map_pow, C_eq_natCast, pow_add]
    ring
  rw [eq, map_add, fold_term, fold_term]

private theorem fold_cross (p q : ℕ) (t : ZMod (q^2)) (i : ℕ) :
    fold p i (crossDifference q 1 t) = bucket p q t i := by
  rw [crossDifference, map_sub, fold_product, fold_product, ← Finset.sum_sub_distrib,
    bucket, sumRange_eq]
  apply Finset.sum_congr rfl
  intro k _
  simp only [one_pow, one_mul, mul_one, pow_succ]
  split_ifs <;> ring

/-- A necessary condition at every index, without any size or order hypothesis. -/
theorem bucket_zero [hp : Fact p.Prime] [hq : Fact q.Prime] (h : q ≠ p)
    {t : ZMod (q^2)} (hd : cyclotomic p (ZMod (q^2)) ∣ crossDifference q 1 t)
    (i : ℕ) : bucket p q t i = 0 := by
  rw [← fold_cross]
  apply fold_zero
  obtain ⟨f,hf⟩ := hd
  have hu : IsUnit (p : ZMod (q^2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hq.out (by decide : 0 < 2)).mpr
      (hq.out.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq.out hp.out).mpr h))
  have he : eval 1 f = 0 := by
    apply hu.mul_left_cancel
    rw [← eval_one_cyclotomic_prime, ← eval_mul, ← hf]
    simp [crossDifference, add_comm]
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr (show IsRoot f 1 from he)
  rw [hf, hg, C_1, ← mul_assoc, cyclotomic_prime_mul_X_sub_one]
  exact dvd_mul_right _ _

#print axioms bucket_zero

end
end Proofs.Beal.VariableCrossBuckets
