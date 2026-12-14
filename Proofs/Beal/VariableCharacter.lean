module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # The obstruction for signed characters in arbitrary odd residue characteristic

After normalization the first coordinate and the sum of the coordinates
determine the signed digit up to a prime-field multiple of the branch
torsion digit. Eliminating the Artin–Schreier variable gives a test which
is exact modulo that line, even when the torsion digit is zero.
-/

@[expose] public section
namespace Proofs.Beal.VariableCharacter
noncomputable section

open Finset

variable {K : Type*} [Field K]

/-- Scaled coordinate with odd index 2j+1. -/
def moment (q j : ℕ) (x : K) : K := (x^(2*j+1)-x^q) / ↑(2*j+1)

/-- Half the branch torsion digit. -/
def shift (q : ℕ) (E : K) : K := E - ∑ j ∈ range (q/2), (↑(2*j+1) : K)⁻¹

/-- The additive digit of one sample with normalized parameter x. -/
def signedDigit (q : ℕ) (E x : K) : K :=
  -2 * (∑ j ∈ range (q/2), x^(2*j+1) / ↑(2*j+1)) + 2*E*x^q

/-- Eliminate g from g - g^q = b and s g^q = n. -/
def resultant (q : ℕ) (s b n : K) : K := (s*b+n)^q - n*s^(q-1)

def combine {ι : Type*} (t : Finset ι) (weight : ι → ℤ) (x : ι → K) (f : K → K) : K :=
  ∑ i ∈ t, (weight i : K) * f (x i)

theorem digit_eq (q : ℕ) (E x : K) :
    signedDigit q E x = 2 * (shift q E * x^q - ∑ j ∈ range (q/2), moment q j x) := by
  simp only [signedDigit, shift, moment, div_eq_mul_inv, sub_mul, sum_sub_distrib,
    ← Finset.mul_sum]
  ring

variable {q : ℕ}

/-- Homogeneity under prime-field rescaling. -/
theorem resultant_scale {a : K} (ha : a^q = a) (s b n : K) :
    resultant q s (a*b) (a*n) = a * resultant q s b n := by
  rw [resultant, resultant, mul_left_comm s, ← mul_add, mul_pow, ha]
  ring

theorem frobenius_line (hq : q.Prime) (s d : K) :
    d*s^(q-1) - d^q = 0 ↔ ∃ c : K, c^q = c ∧ d = s*c := by
  constructor
  · intro h
    by_cases hs : s = 0
    · rw [hs, zero_pow (by have := hq.two_le; omega), mul_zero, zero_sub, neg_eq_zero] at h
      refine ⟨0,zero_pow hq.ne_zero,?_⟩
      rw [mul_zero]
      exact of_not_not fun e => pow_ne_zero q e h
    refine ⟨d/s, ?_, (mul_div_cancel₀ d hs).symm⟩
    rw [div_pow, div_eq_div_iff (pow_ne_zero _ hs) hs, ← sub_eq_zero.mp h, mul_assoc,
      ← pow_succ, Nat.sub_add_cancel hq.one_le]
  · rintro ⟨c,hc,rfl⟩
    rw [mul_pow, hc, mul_right_comm, ← pow_succ', Nat.sub_add_cancel hq.one_le, sub_self]

section Characteristic
variable [CharP K q]

/-- The resultant equals a twisted Frobenius difference of the half digit. -/
theorem resultant_eq (hq : q.Prime) (s g n : K) :
    resultant q s (g-g^q) n = (s*g^q-n)*s^(q-1) - (s*g^q-n)^q := by
  let _ : Fact q.Prime := ⟨hq⟩
  rw [resultant, show s*(g-g^q)+n = s*g - (s*g^q-n) by ring, sub_pow_char, mul_pow,
    sub_mul, mul_right_comm s (g^q) (s^(q-1)), ← pow_succ', Nat.sub_add_cancel hq.one_le]
  ring

/-- A zero test is equivalent to membership in the line spanned by s
over the prime field. This handles the branch torsion in the split case. -/
theorem resultant_zero_iff (hq : q.Prime) (s g n : K) :
    resultant q s (g-g^q) n = 0 ↔ ∃ c : K, c^q = c ∧ s*g^q-n = s*c := by
  rw [resultant_eq hq, frobenius_line hq]

variable {ι : Type*} (t : Finset ι) (weight : ι → ℤ) (x : ι → K)

theorem combine_pow (hq : q.Prime) :
    combine t weight x (fun y => y^q) = (combine t weight x id)^q := by
  let _ : Fact q.Prime := ⟨hq⟩
  unfold combine
  rw [sum_pow_char]
  exact sum_congr rfl fun i _ => by
    rw [mul_pow, show (weight i : K)^q = weight i from map_intCast (frobenius K q) (weight i)]
    rfl

theorem combine_first (hq : q.Prime) :
    combine t weight x (moment q 0) = combine t weight x id - (combine t weight x id)^q := by
  rw [← combine_pow t weight x hq]
  simp [combine, moment, mul_sub, sum_sub_distrib]

theorem combine_digit (hq : q.Prime) (E : K) :
    combine t weight x (signedDigit q E) = 2 * (shift q E * (combine t weight x id)^q -
      ∑ j ∈ range (q/2), combine t weight x (moment q j)) := by
  rw [← combine_pow t weight x hq]
  unfold combine
  rw [sum_comm (s := range (q/2)), mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [digit_eq, ← mul_sum]
  ring

/-- A finite nonvanishing test for the target excludes *all* torsion
translates of *every* weighted sum with the prescribed coordinates. -/
theorem outside_line (hq : q.Prime) (odd : Odd q) {a E : K} {v : ℕ → K}
    (ha : a^(q-1) = 1)
    (mom : ∀ j < q/2, combine t weight x (moment q j) = a * v j)
    (test : resultant q (shift q E) (v 0) (∑ j ∈ range (q/2), v j) ≠ 0)
    (c : K) (hc : c^q = c) :
    combine t weight x (signedDigit q E) ≠ 2 * shift q E * c := by
  have a0 : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by have := hq.two_le; omega)] at ha
    exact zero_ne_one ha
  have aq : a^q = a := by
    calc
      _ = a^(q-1+1) := by rw [Nat.sub_add_cancel hq.one_le]
      _ = _ := by rw [pow_succ, ha, one_mul]
  have two : (2:K) ≠ 0 := by
    have ne : ¬ q ∣ 2 := fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      have := hq.two_le
      obtain ⟨k,hk⟩ := odd
      omega
    exact_mod_cast mt (CharP.cast_eq_zero_iff K q 2).mp ne
  have nz := mul_ne_zero a0 test
  rw [← resultant_scale aq, ← mom 0 (by have := hq.two_le; omega), combine_first t weight x hq,
    mul_sum] at nz
  have he : (∑ j ∈ range (q/2), a*v j) = ∑ j ∈ range (q/2), combine t weight x (moment q j) :=
    sum_congr rfl fun j hj => (mom j (mem_range.mp hj)).symm
  rw [he] at nz
  intro h
  rw [combine_digit t weight x hq, mul_assoc] at h
  exact nz ((resultant_zero_iff hq ..).mpr ⟨c,hc,mul_left_cancel₀ two h⟩)

theorem nonzero_combination (hq : q.Prime) (odd : Odd q) {a E : K} {v : ℕ → K}
    (ha : a^(q-1) = 1)
    (mom : ∀ j < q/2, combine t weight x (moment q j) = a * v j)
    (test : resultant q (shift q E) (v 0) (∑ j ∈ range (q/2), v j) ≠ 0) :
    combine t weight x (signedDigit q E) ≠ 0 := by
  simpa only [mul_zero] using outside_line t weight x hq odd ha mom test 0 (zero_pow hq.ne_zero)

end Characteristic

section Degree
open Polynomial

/-- Clearing the common denominator in all three branches. On the axis
the final factor C is (1-X²)^((q-1)²), and on the diagonals it is 1. -/
def cleared {R : Type*} [CommRing R] (q : ℕ) (r S A C : R) : R :=
  (S+r^(q-1)*A)^q - A*S^(q-1)*C

theorem clear_resultant {r s b S A C : K} (hq : 1 ≤ q)
    (hs : s*r^(q-1) = S) (hb : b^(q-1)*C = r^(q-1)) :
    (r^(q-1))^q * resultant q s b (b*A) = b^q * cleared q r S A C := by
  have dec (x : K) : x^q = x^(q-1)*x := by rw [← pow_succ, Nat.sub_add_cancel hq]
  rw [resultant, cleared, mul_sub, mul_sub]
  congr 1
  · rw [← mul_pow, ← mul_pow, ← hs]
    ring
  · rw [dec (r^(q-1)), dec b, ← hs, mul_pow]
    calc
      _ = (r^(q-1))^(q-1) * (b^(q-1)*C) * (b*A*s^(q-1)) := by rw [hb]
      _ = _ := by ring

theorem diagonal_degree (hq : 1 < q) {S : K[X]} (hs : S.natDegree = 2*(q-1)) :
    (cleared q X S 1 1).natDegree = 2*q*(q-1) := by
  have small : (X^(q-1) : K[X]).natDegree < S.natDegree := by
    rw [natDegree_X_pow, hs]
    omega
  have big : (S^(q-1)).natDegree < ((S+X^(q-1))^q).natDegree := by
    rw [natDegree_pow, natDegree_pow, natDegree_add_eq_left_of_natDegree_lt small, hs]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  rw [cleared, mul_one, one_mul, mul_one, natDegree_sub_eq_left_of_natDegree_lt big,
    natDegree_pow, natDegree_add_eq_left_of_natDegree_lt small, hs]
  ring

/-- Exact axis degree, including a possible drop in the degree of S. -/
theorem axis_degree (hq : 3 ≤ q) {S A : K[X]} (ns : S ≠ 0) (na : A ≠ 0)
    (hs : S.natDegree ≤ q-1) (ha : A.natDegree = q-3) :
    (cleared q X S A ((1-X^2)^((q-1)^2))).natDegree =
      q-3 + (q-1)*S.natDegree + (q-1)^2*2 := by
  have dh : (1-X^2 : K[X]).natDegree = 2 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt (by simp), natDegree_X_pow]
  have nh : (1-X^2 : K[X]) ≠ 0 := fun h => by simp [h] at dh
  have right :
      (A*S^(q-1)*(1-X^2)^((q-1)^2)).natDegree =
        q-3 + (q-1)*S.natDegree + (q-1)^2*2 := by
    rw [natDegree_mul (mul_ne_zero na (pow_ne_zero _ ns)) (pow_ne_zero _ nh),
      natDegree_mul na (pow_ne_zero _ ns), natDegree_pow, natDegree_pow, dh, ha]
  have left : (S+X^(q-1)*A).natDegree ≤ q-3 + (q-1) := by
    refine (natDegree_add_le _ _).trans (max_le (by omega) ?_)
    rw [natDegree_X_pow_mul _ na, ha]
  rw [cleared, natDegree_sub_eq_right_of_natDegree_lt, right]
  rw [right, natDegree_pow]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left q left)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show 3+u-3=u by omega, show 3+u-1=u+2 by omega]
  nlinarith

theorem axis_bound (hq : 3 ≤ q) {S A : K[X]} (ns : S ≠ 0) (na : A ≠ 0)
    (hs : S.natDegree ≤ q-1) (ha : A.natDegree = q-3) :
    let P := cleared q X S A ((1-X^2)^((q-1)^2))
    0 < P.natDegree ∧ P.natDegree ≤ 3*q^2-5*q := by
  dsimp only
  rw [axis_degree hq ns na hs ha]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show 3+u-3=u by omega, show 3+u-1=u+2 by omega]
  rw [show 3*(3+u)^2-5*(3+u)=3*u^2+13*u+12 by
    exact Nat.sub_eq_of_eq_add (by ring)]
  have le := Nat.mul_le_mul_left (3+u-1) hs
  rw [show 3+u-1=u+2 by omega] at le
  constructor
  · positivity
  · nlinarith

/-- At least one of any sufficiently large family of distinct embeddings
passes the resultant test. All quantities are allowed to vary by place. -/
theorem exists_nonzero_resultant {ι : Type*} [Fintype ι] (hq : 1 ≤ q)
    {r s b : ι → K} (inj : Function.Injective r) (bn : ∀ i, b i ≠ 0)
    {S A C : K[X]} (hs : ∀ i, s i * (r i)^(q-1) = S.eval (r i))
    (hb : ∀ i, (b i)^(q-1) * C.eval (r i) = (r i)^(q-1))
    (deg : 0 < (cleared q X S A C).natDegree ∧
      (cleared q X S A C).natDegree < Fintype.card ι) :
    ∃ i, resultant q (s i) (b i) (b i * A.eval (r i)) ≠ 0 := by
  by_contra! bad
  have ev (i : ι) : (cleared q X S A C).eval (r i) = 0 := by
    have h := clear_resultant (A:=A.eval (r i)) hq (hs i) (hb i)
    rw [bad, mul_zero, eq_comm] at h
    simpa only [cleared, eval_sub, eval_add, eval_mul, eval_pow, eval_X] using
      (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (bn i))
  have z := eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj ev deg.2
  simpa [z] using deg.1

/-- The uniform threshold 3q²−5q covers both shapes. The degree
requirements are on the small input polynomials, before elimination. -/
theorem uniform_resultant {ι : Type*} [Fintype ι] (hq : 3 ≤ q)
    {r s b : ι → K} (inj : Function.Injective r) (bn : ∀ i, b i ≠ 0)
    {S A C : K[X]} (hs : ∀ i, s i * (r i)^(q-1) = S.eval (r i))
    (hb : ∀ i, (b i)^(q-1) * C.eval (r i) = (r i)^(q-1))
    (shape : (A = 1 ∧ C = 1 ∧ S.natDegree = 2*(q-1)) ∨
      (C = (1-X^2)^((q-1)^2) ∧ S ≠ 0 ∧ A ≠ 0 ∧ S.natDegree ≤ q-1 ∧ A.natDegree = q-3))
    (size : 3*q^2-5*q < Fintype.card ι) :
    ∃ i, resultant q (s i) (b i) (b i * A.eval (r i)) ≠ 0 := by
  apply exists_nonzero_resultant (by omega : 1 ≤ q) inj bn hs hb
  rcases shape with ⟨rfl,rfl,h⟩ | ⟨rfl,ns,na,ds,da⟩
  · rw [diagonal_degree (by omega) h]
    refine ⟨Nat.mul_pos (by omega) (by omega), lt_of_le_of_lt ?_ size⟩
    apply Nat.le_sub_of_add_le
    have le : q-1+1 = q := by omega
    nlinarith
  · have h := axis_bound hq ns na ds da
    exact ⟨h.1, h.2.trans_lt size⟩

end Degree

#print axioms resultant_zero_iff
#print axioms outside_line
#print axioms nonzero_combination
#print axioms clear_resultant
#print axioms diagonal_degree
#print axioms axis_bound
#print axioms exists_nonzero_resultant
#print axioms uniform_resultant

end
end Proofs.Beal.VariableCharacter
