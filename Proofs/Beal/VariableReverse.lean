module

public import Proofs.Beal.VariableNorm
import Mathlib.Tactic

/-! # Reversal and norm transfer on the variable-degree cusp

For a nonzero parameter t the abscissa is x + t⁻². The parity and degree
bounds turn the parameter polynomials into polynomials in this abscissa.
Products of the two opposite parameter factors give the abscissa factors,
including multiplicities.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp

open Polynomial
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {R : Type*} [CommRing R]

def factors (s : Multiset R) : R[X] := (s.map fun t => X-C t).prod
def radicand (q : ℕ) (x d : R) : R[X] := (1+C x*X^2)^q+C d*X^(2*q)

theorem factors_monic (s : Multiset R) : (factors s).Monic :=
  monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem factors_cons (t : R) (s : Multiset R) :
    factors (t ::ₘ s) = (X-C t)*factors s := by simp [factors]

theorem factors_degree [Nontrivial R] (s : Multiset R) : (factors s).natDegree = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [factors]
  | cons t s ih =>
    rw [factors_cons, (monic_X_sub_C _).natDegree_mul (factors_monic s),
      natDegree_X_sub_C, ih, Multiset.card_cons, Nat.add_comm]

theorem factors_add (s u : Multiset R) : factors (s+u) = factors s * factors u := by
  simp [factors]

theorem factors_repeat (t : R) (n : ℕ) :
    factors (Multiset.replicate n t) = (X-C t)^n := by simp [factors]

theorem radicand_fits (q : ℕ) (x d : R) : Fits (2*q) 0 (radicand q x d) :=
  Fits.radicand _ _

theorem radicand_even (q : ℕ) (x d : R) : (radicand q x d).comp (-X) = radicand q x d := by
  simp only [radicand, add_comp, mul_comp, pow_comp, one_comp, C_comp, X_comp, neg_sq,
    (even_two.mul_right q).neg_pow]

variable {k : Type*} [Field k]

def pointX (ι : R →+* k) (x t : R) : k := ι x + 1/(ι t)^2
def pointY (q : ℕ) (ι : R →+* k) (S : R → R) (t : R) : k := ι (S t)/(ι t)^q

variable {ι : R →+* k} {x d : R} {q : ℕ} {S : R → R}

private theorem incl_nz (hι : Function.Injective ι) {t : R} (h : t ≠ 0) : ι t ≠ 0 :=
  (map_ne_zero_iff ι hι).mpr h

private theorem radicand_eval (hι : Function.Injective ι) (q : ℕ) (x d t : R) (ht : t ≠ 0) :
    ι ((radicand q x d).eval t) = ((pointX ι x t)^q + ι d) * (ι t ^ q)^2 := by
  have nt := incl_nz hι ht
  simp only [radicand, eval_add, eval_pow, eval_one, eval_mul, eval_C, eval_X, map_add,
    map_pow, map_one, map_mul, pointX]
  rw [add_mul, ← pow_mul, Nat.mul_comm q 2, pow_mul, ← mul_pow,
    add_mul, one_div, inv_mul_cancel₀ (pow_ne_zero _ nt), ← pow_mul, add_comm _ (1:k)]

theorem point_curve (hι : Function.Injective ι)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) {t : R} (ht : t ≠ 0) :
    (pointX ι x t)^q = (pointY q ι S t)^2 - ι d := by
  rw [pointY, div_pow, ← map_pow, hs, radicand_eval hι q x d t ht,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 (pow_ne_zero _ (incl_nz hι ht))), add_sub_cancel_right]

private theorem many_points [CharZero R] (hι : Function.Injective ι) (x : R) (F G : k[X])
    (he : ∀ t : R, t ≠ 0 → F.eval (pointX ι x t) = G.eval (pointX ι x t)) : F = G := by
  let f (m : ℕ) := pointX ι x ((m+1:ℕ):R)
  have inj : Function.Injective f := by
    intro i j eq
    dsimp only [f, pointX] at eq
    rw [add_right_inj, one_div, one_div, inv_inj, ← map_pow, ← map_pow] at eq
    have h : ((i+1:ℕ):R)^2 = ((j+1:ℕ):R)^2 := hι eq
    have hn : (i+1)^2 = (j+1)^2 := by exact_mod_cast h
    nlinarith
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨m,rfl⟩
  exact he _ (Nat.cast_ne_zero.mpr m.succ_ne_zero)

/-- Reversal turns a term of exponent i into a power of X−x with
exponent (n−i−a)/2. The ordinate term has offset a = q. -/
private theorem reverse_exists (hι : Function.Injective ι) (x : R)
    {n a : ℕ} {P : R[X]} (fit : Fits n a P) :
    ∃ A : k[X], ∀ t : R, t ≠ 0 →
      ι t ^ n * A.eval (pointX ι x t) = ι t ^ a * ι (P.eval t) := by
  refine ⟨∑ i ∈ P.support, C (ι (P.coeff i)) * (X-C (ι x))^((n-(i+a))/2), ?_⟩
  intro t ht
  have h := incl_nz hι ht
  rw [eval_finsetSum, Finset.mul_sum, eval_eq_sum, Polynomial.sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have := fit i (mem_support_iff.mp hi)
  let e := (n-(i+a))/2
  have pe : ι t ^ n = ι t ^ (i+a) * ((ι t)^2)^e := by
    rw [← pow_mul, ← pow_add, show i+a+2*e=n by unfold e; omega]
  rw [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C, pointX, add_sub_cancel_left,
    map_mul, map_pow, pe, div_pow, one_pow, pow_add]
  change _ * ((ι t)^2)^e * (ι (P.coeff i) * (1 / ((ι t)^2)^e)) = _
  field_simp

private def xFactors (ι : R →+* k) (x : R) (s : Multiset R) : k[X] :=
  (s.map fun v => X - C (pointX ι x v)).prod

private def squares (ι : R →+* k) (s : Multiset R) : k :=
  (s.map fun v => ι v ^ 2).prod

private theorem squares_ne (hι : Function.Injective ι) (s : Multiset R) (nz : ∀ v ∈ s, v ≠ 0) :
    squares ι s ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [squares]
  | cons v s ih =>
    rw [Multiset.forall_mem_cons] at nz
    simpa only [squares, Multiset.map_cons, Multiset.prod_cons] using
      mul_ne_zero (pow_ne_zero 2 (incl_nz hι nz.1)) (ih nz.2)

private theorem pair_eval (hι : Function.Injective ι) (x t v : R) (ht : t ≠ 0) (hv : v ≠ 0) :
    ι ((t-v)*(-t-v)) = (ι t)^2 * (ι v)^2 * (pointX ι x t - pointX ι x v) := by
  have nt := incl_nz hι ht
  have nv := incl_nz hι hv
  rw [map_mul, map_sub, map_sub, map_neg, pointX, pointX]
  field_simp
  ring

private theorem product_eval (hι : Function.Injective ι) (x : R) (s : Multiset R)
    (nz : ∀ v ∈ s, v ≠ 0) (t : R) (ht : t ≠ 0) :
    ι ((factors s).eval t * (factors s).eval (-t)) =
      (ι t ^ s.card)^2 * squares ι s * (xFactors ι x s).eval (pointX ι x t) := by
  induction s using Multiset.induction_on with
  | empty => simp [factors,squares,xFactors]
  | cons v s ih =>
    rw [Multiset.forall_mem_cons] at nz
    have xs : xFactors ι x (v ::ₘ s) = (X-C (pointX ι x v))*xFactors ι x s := by simp [xFactors]
    have sqs : squares ι (v ::ₘ s) = ι v ^ 2 * squares ι s := by simp [squares]
    rw [factors_cons, eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_X, eval_C, eval_C,
      mul_mul_mul_comm, map_mul, pair_eval hι x t v ht nz.1, ih nz.2, xs, sqs,
      Multiset.card_cons, pow_succ, eval_mul, eval_sub, eval_X, eval_C]
    ring

private theorem transfer [CharZero R] (hι : Function.Injective ι) (s : Multiset R)
    (P Q : R[X]) (A B : k[X])
    (pa : ∀ t : R, t ≠ 0 → ι t ^ s.card * A.eval (pointX ι x t) = ι (P.eval t))
    (qb : ∀ t : R, t ≠ 0 → ι t ^ s.card * B.eval (pointX ι x t) = ι t ^ q * ι (Q.eval t))
    (nz : ∀ v ∈ s, v ≠ 0) {u : R}
    (fac : P^2-radicand q x d*Q^2 = C u * factors s * (factors s).comp (-X)) :
    A^2 - (X^q + C (ι d))*B^2 = C (ι u * squares ι s) * xFactors ι x s := by
  apply many_points hι x
  intro t ht
  apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero s.card (incl_nz hι ht)))
  have hq := congrArg (fun v : k => v^2) (qb t ht)
  calc
    _ = ι ((P^2-radicand q x d*Q^2).eval t) := by
      simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_C, eval_X, map_sub,
        map_mul, map_pow, radicand_eval hι q x d t ht, ← pa t ht]
      linear_combination -((pointX ι x t)^q + ι d) * hq
    _ = _ := by
      rw [fac, eval_mul, eval_mul, eval_C, eval_comp, eval_neg, eval_X, mul_assoc,
        map_mul, product_eval hι x s nz t ht, eval_mul, eval_C]
      ring

private theorem transfer_free (hι : Function.Injective ι) (t : R) (ht : t ≠ 0)
    {n : ℕ} {P Q : R[X]} {A B : k[X]}
    (pa : ι t ^ n * A.eval (pointX ι x t) = ι (P.eval t))
    (qb : ι t ^ n * B.eval (pointX ι x t) = ι t ^ q * ι (Q.eval t))
    (free : P.eval t - S t * Q.eval t ≠ 0) :
    A.eval (pointX ι x t) - pointY q ι S t * B.eval (pointX ι x t) ≠ 0 := by
  have nz := pow_ne_zero q (incl_nz hι ht)
  intro eq
  apply incl_nz hι free
  rw [map_sub, map_mul, ← pa, sub_eq_zero.mp eq, mul_left_comm, qb, pointY,
    ← mul_assoc, div_mul_cancel₀ _ nz, sub_self]

/-- A split norm in the parameter descends to a split norm in the abscissa.
Nonvanishing on the conjugate branch is preserved point by point. -/
theorem reverse_norm [CharZero R] (hι : Function.Injective ι) {s : Multiset R} {P Q : R[X]}
    (sh : Shape q s.card P Q) (nz : ∀ t ∈ s, t ≠ 0)
    (fac : ∃ u : R, IsUnit u ∧ P^2-radicand q x d*Q^2 = C u * factors s * (factors s).comp (-X))
    (free : ∀ t ∈ s, P.eval t - S t * Q.eval t ≠ 0) :
    ∃ (A B : k[X]) (v : k), v ≠ 0 ∧
      A^2 - (X^q+C (ι d))*B^2 = C v * (s.map fun t => X-C (pointX ι x t)).prod ∧
      ∀ t ∈ s, A.eval (pointX ι x t) - pointY q ι S t * B.eval (pointX ι x t) ≠ 0 := by
  obtain ⟨u,hu,fac⟩ := fac
  obtain ⟨A,pa⟩ := reverse_exists hι x sh.1
  obtain ⟨B,qb⟩ := reverse_exists hι x sh.2
  simp only [pow_zero, one_mul] at pa
  refine ⟨A,B,ι u * squares ι s, mul_ne_zero (incl_nz hι hu.ne_zero) (squares_ne hι s nz),
    transfer hι s P Q A B pa qb nz fac, ?_⟩
  intro t ht
  exact transfer_free hι t (nz _ ht) (pa _ (nz _ ht)) (qb _ (nz _ ht)) (free _ ht)

#print axioms point_curve
#print axioms reverse_norm

end
end Proofs.Beal.VariableCusp
