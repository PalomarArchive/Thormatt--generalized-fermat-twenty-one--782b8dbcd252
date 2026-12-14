module

public import Proofs.Beal.VariableLinear
import Mathlib.Tactic

/-! # The first digit of a translated q-th power

Differentiate the two exact quotients by q before reducing their
coefficients. Over the residue field the derivatives contain powers
with exponent q−1, whose coefficients satisfy geometric recurrences.
At a gap the exponent is nonzero modulo q, so the derivative determines
the required coefficient without choosing any representative of a unit.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp

open Polynomial
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

variable {R K : Type*} [CommRing R] [Field K] {π : R →+* K}
variable {q g : ℕ} [Fact q.Prime] [CharP K q]
variable {x d t : R} {S H B k : R[X]}

private theorem red_C (π : R →+* K) (x : R) : red π (C x) = C (π x) := map_C ..
private theorem red_X (π : R →+* K) : red π X = X := map_X _
private theorem red_derivative (π : R →+* K) (F : R[X]) :
    derivative (red π F) = red π (derivative F) := derivative_map ..

theorem radicand_unit (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (hd : (q:R) ∣ x^q+d) :
    (q:R[X]) ∣ (1+C x*X^2)^q+C d*X^(2*q)-1 := by
  rw [poly_dvd_iff ker]
  have h := (ker _).mpr hd
  rw [map_add, map_pow] at h
  simp only [map_sub, map_add, map_mul, map_pow, red_C, red_X, map_one]
  rw [add_pow_char, one_pow, mul_pow, ← pow_mul, ← map_pow, add_assoc, ← add_mul, ← map_add,
    h, map_zero, zero_mul, add_zero, sub_self]

private theorem shift_dvd (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (t : R) :
    (q:R[X]) ∣ (X-C t)^q-(X^q-C (t^q)) := by
  rw [poly_dvd_iff ker]
  simp only [map_sub, map_pow, red_C, red_X, sub_pow_char, sub_self]

private theorem shift_coeff (u : K) (a : ℕ) (ha : a < q) :
    ((X-C u)^(q-1)).coeff (q-(a+1)) = u^a := by
  let F := (X-C u)^(q-1)
  have hf : (X-C u)*F = X^q-C (u^q) := by
    rw [show (X-C u)*F = (X-C u)^q by
      unfold F; rw [← pow_succ', Nat.sub_add_cancel (by omega)], sub_pow_char, map_pow]
  have eq (i : ℕ) : F.coeff i - u * F.coeff (i+1) = if i+1=q then 1 else 0 := by
    have e := congrArg (fun f : K[X] => f.coeff (i+1)) hf
    simpa only [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_X_pow, coeff_C,
      Nat.succ_ne_zero, ite_false, sub_zero] using e
  change F.coeff _ = _
  induction a with
  | zero =>
    have deg : F.natDegree < q := by
      unfold F
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      omega
    have e := eq (q-1)
    rw [Nat.sub_add_cancel (by omega), ite_eq_left rfl, coeff_eq_zero_of_natDegree_lt deg,
      mul_zero, sub_zero] at e
    simpa using e
  | succ a ih =>
    have e := eq (q-(a+2))
    rw [show q-(a+2)+1=q-(a+1) by omega, ite_eq_right (by omega), ih (by omega), sub_eq_zero] at e
    exact e.trans (pow_succ' u a).symm

private theorem rad_coeff (z : K) (a : ℕ) (ha : a < q) :
    ((1+C z*X^2)^(q-1)).coeff (2*a) = (-z)^a := by
  let F := (1+C z*X^2)^(q-1)
  have hf : (1+C z*X^2)*F = 1+C (z^q)*X^(2*q) := by
    rw [show (1+C z*X^2)*F = (1+C z*X^2)^q by
      unfold F; rw [← pow_succ', Nat.sub_add_cancel (by omega)], add_pow_char, one_pow,
      mul_pow, ← pow_mul, map_pow]
  change F.coeff _ = _
  induction a with
  | zero => simp [F,coeff_zero_eq_eval_zero]
  | succ a ih =>
    have e := congrArg (fun f : K[X] => f.coeff (2*a+2)) hf
    simp only [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_pow_mul,
      coeff_one, coeff_X_pow, ite_eq_right (show 2*a+2≠0 by omega),
      ite_eq_right (show 2*a+2≠2*q by omega), mul_zero, add_zero] at e
    rw [ih (by omega)] at e
    rw [Nat.mul_succ, pow_succ']
    linear_combination e

omit [Fact q.Prime] in
private theorem small_ne {A : Type*} [CommRing A] [CharP A q] {a : ℕ}
    (ha : 0 < a) (hlt : a < q) : (a:A) ≠ 0 :=
  fun h => Nat.not_dvd_of_pos_of_lt ha hlt ((CharP.cast_eq_zero_iff A q a).mp h)

private theorem two_ne {A : Type*} [CommRing A] [CharP A q] (hg : 2*g+1 = q) :
    (2:A) ≠ 0 := by
  have hq : q.Prime := Fact.out
  have := hq.two_le
  simpa using small_ne (A:=A) (q:=q) (a:=2) (by decide) (by omega)

variable [IsDomain R] [CharZero R]

omit [IsDomain R] in
private theorem q_ne (q : ℕ) [Fact q.Prime] : (q:R[X]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)

private theorem root_digit (hH : (1+C x*X^2)^q+C d*X^(2*q)-1 = (q:R[X])*H)
    (hs : Root q ((1+C x*X^2)^q+C d*X^(2*q)) S 2) (π : R →+* K) :
    ∃ k : R[X], S = 1+q*k ∧ red π k + red π k = red π H := by
  obtain ⟨k,hk⟩ := hs.unit
  refine ⟨k, by linear_combination hk, ?_⟩
  obtain ⟨b,hb⟩ := hs.square
  rw [show S = 1+q*k by linear_combination hk] at hb
  have step : k+k-H = q*(b-k^2) := by
    apply mul_left_cancel₀ (q_ne q)
    linear_combination hb + hH
  have e := congrArg (red π) step
  rw [map_sub,map_add,map_mul,red_q (CharP.cast_eq_zero K q),zero_mul,sub_eq_zero] at e
  exact e

omit [CharP K q] in
private theorem shift_derivative (hB : (X-C t)^q-(X^q-C (t^q)) = (q:R[X])*B) :
    derivative (red π B) = (X-C (π t))^(q-1)-X^(q-1) := by
  have e := congrArg (derivative (R:=R)) hB
  rw [show (q:R[X]) = C (q:R) by simp, derivative_C_mul, map_sub, derivative_pow,
    map_sub, derivative_X, derivative_C, sub_zero, mul_one, map_sub, derivative_X_pow,
    derivative_C, sub_zero, ← mul_sub, map_natCast] at e
  have eq := mul_left_cancel₀ (q_ne q) e
  rw [red_derivative, ← eq, map_sub, map_pow, map_sub, red_X, red_C, map_pow, red_X]

private theorem root_derivative (hg : 2*g+1=q)
    (hH : (1+C x*X^2)^q+C d*X^(2*q)-1 = (q:R[X])*H)
    (hk : red π k + red π k = red π H) :
    derivative (red π k) = C (π x)*X*(1+C (π x)*X^2)^(q-1)+C (π d)*X^(2*q-1) := by
  have e := congrArg (derivative (R:=R)) hH
  rw [show (q:R[X]) = C (q:R) by simp, derivative_C_mul, map_sub, derivative_one, sub_zero,
    map_add, derivative_pow, map_add, derivative_one, zero_add, derivative_C_mul,
    derivative_X_pow, derivative_C_mul, derivative_X_pow] at e
  simp only [Nat.cast_mul, Nat.cast_ofNat, map_mul, map_ofNat, map_natCast,
    show 2-1 = (1:ℕ) by decide, pow_one] at e
  have eq : derivative H = 2*(C x*X*(1+C x*X^2)^(q-1)+C d*X^(2*q-1)) := by
    apply mul_left_cancel₀ (q_ne q)
    linear_combination -e
  apply mul_left_cancel₀ (two_ne (A:=K[X]) hg)
  rw [two_mul, ← map_add, hk, red_derivative, eq]
  simp only [map_mul, map_add, map_pow, map_one, map_ofNat, red_X, red_C]

omit [CharP K q] in
private theorem shift_degree (hB : (X-C t)^q-(X^q-C (t^q)) = (q:R[X])*B) :
    (red π B).natDegree ≤ q := by
  apply natDegree_map_le.trans
  have nz : (q:R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  rw [← natDegree_C_mul (p:=B) nz, map_natCast, ← hB]
  apply (natDegree_sub_le ..).trans
  rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  exact max_le le_rfl ((natDegree_sub_le ..).trans (by simp))

private theorem root_fits (hg : 2*g+1=q)
    (hH : (1+C x*X^2)^q+C d*X^(2*q)-1 = (q:R[X])*H)
    (hk : red π k + red π k = red π H) : Fits (2*q) 0 (red π k) := by
  intro i hi
  have hit : (red π H).coeff i ≠ 0 := by
    rw [← hk, coeff_add, ← two_mul]
    exact mul_ne_zero (two_ne hg) hi
  have hir : H.coeff i ≠ 0 := by
    change (H.map π).coeff i ≠ 0 at hit
    rw [coeff_map] at hit
    exact fun h => hit (by rw [h,map_zero])
  by_cases hiz : i = 0
  · omega
  apply Fits.radicand x d
  have e := congrArg (fun f : R[X] => f.coeff i) hH
  simp only [coeff_sub, coeff_natCast_mul, coeff_one, ite_eq_right hiz, sub_zero] at e
  rw [e]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)) hir

private theorem sample_coeff {F T : K[X]} {u z w : K} (hg : 2*g+1=q)
    (hF : derivative F = (X-C u)^(q-1)-X^(q-1))
    (hT : derivative T = C z*X*(1+C z*X^2)^(q-1)+C w*X^(2*q-1))
    (j : ℕ) (hj : j < g) :
    (F+C (u^q)*T).coeff (q-(2*j+1)) =
      -(u^(2*j+1)-(-z)^(g-j)*u^q)/↑(2*j+1) := by
  let a := g-j-1
  let r := 2*j+1
  have hr : r < q := by omega
  have hu := shift_coeff u r hr
  rw [show q-(r+1) = 2*a+1 by omega] at hu
  have e := congrArg (fun f : K[X] => f.coeff (2*a+1)) hF
  simp only [coeff_derivative, coeff_sub, hu, coeff_X_pow, ite_eq_right
    (show 2*a+1 ≠ q-1 by omega), sub_zero] at e
  have f := congrArg (fun f : K[X] => f.coeff (2*a+1)) hT
  simp only [mul_assoc, coeff_derivative, coeff_add, coeff_C_mul, coeff_X_mul, coeff_X_pow,
    ite_eq_right (show 2*a+1 ≠ 2*q-1 by omega), mul_zero, add_zero] at f
  rw [rad_coeff z a (by omega : a < q)] at f
  have cast : (↑(2*a+1) + 1 : K) = -(r:K) := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_succ, ← Nat.cast_add,
      show 2*a+1+1+r = q by omega]
    exact CharP.cast_eq_zero K q
  rw [cast] at e f
  rw [show q-(2*j+1) = 2*a+1+1 by omega, coeff_add, coeff_C_mul,
    eq_div_iff (small_ne (by omega) hr), show g-j = a+1 by omega, pow_succ' (-z)]
  linear_combination -e - u^q*f

/-- The leading error of q copies of a parameter, before parity corrections.
Its g gap coefficients encode the odd powers of the parameter. -/
theorem sample_digit (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (hg : 2*g+1=q)
    (hd : (q:R) ∣ x^q+d) (t : R)
    (hs : Root q ((1+C x*X^2)^q+C d*X^(2*q)) S 2) :
    ∃ E : R[X], (X-C t)^q = X^q-C (t^q)*S+(q:R[X])*E ∧
      (red π E).natDegree ≤ 2*q ∧
      (∀ i : ℕ, q < i → i%2=1 → (red π E).coeff i = 0) ∧
      ∀ j : ℕ, j < g → (red π E).coeff (q-(2*j+1)) =
        -((π t)^(2*j+1)-(-π x)^(g-j)*(π t)^q)/↑(2*j+1) := by
  obtain ⟨B,hB⟩ := shift_dvd ker t
  obtain ⟨H,hH⟩ := radicand_unit ker hd
  obtain ⟨k,hS,hk⟩ := root_digit hH hs π
  have deg := shift_degree (π:=π) hB
  have fit := root_fits hg hH hk
  refine ⟨B+C (t^q)*k, ?_, ?_⟩
  · rw [hS]
    linear_combination hB
  rw [map_add, map_mul, red_C, map_pow]
  refine ⟨?_, ?_, sample_coeff hg (shift_derivative hB) (root_derivative hg hH hk)⟩
  · exact (natDegree_add_le ..).trans (max_le (by omega) ((natDegree_C_mul_le ..).trans fit.degree))
  · intro i hi ho
    have ht : (red π k).coeff i = 0 := by
      by_contra nz
      have := fit i nz
      omega
    rw [coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (deg.trans_lt hi), ht,
      mul_zero, add_zero]

#print axioms radicand_unit
#print axioms sample_digit
end
end Proofs.Beal.VariableCusp
