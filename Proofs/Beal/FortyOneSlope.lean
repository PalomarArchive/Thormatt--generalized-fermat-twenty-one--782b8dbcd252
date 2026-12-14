module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Basic

/-! # Rational branches for the signature (41, 41, 7)

The first two coefficients of the Frobenius congruence restrict the rational
slope modulo 49. The two integer seventh powers then exclude the positive
diagonal and the ramified axes. -/

@[expose] public section
namespace Proofs.Beal.FortyOneSlope

open Polynomial

/-- Cross multiplication of the Frobenius congruence on the quotient of
the two conjugate linear factors. -/
noncomputable def crossDifference (a b : ZMod 49) : (ZMod 49)[X] :=
  (C a + C b * X)^7 * (C b + C a * X^7) -
  (C b + C a * X)^7 * (C a + C b * X^7)

/-- The constant and linear coefficients already restrict the slope to
the two axes and the two diagonals in the projective line modulo 49. -/
theorem slope {x y : ZMod 49} (hp : 7*x ≠ 0 ∨ 7*y ≠ 0)
    (hf : crossDifference x y = 0) :
    x = 0 ∨ y = 0 ∨ x = y ∨ x+y = 0 := by
  have constant := congrArg (eval 0) hf
  have linear := congrArg (fun f => eval 0 (derivative f)) hf
  simp [crossDifference, sub_eq_zero] at constant
  simp [crossDifference, derivative_mul, derivative_pow, sub_eq_zero] at linear
  have test : ∀ a b : ZMod 49, (7*a ≠ 0 ∨ 7*b ≠ 0) →
      a^7*b = b^7*a → 7*a^6*b*b = 7*b^6*a*a →
      a = 0 ∨ b = 0 ∨ a = b ∨ a+b = 0 := by decide +kernel
  exact test x y hp constant linear

private theorem seven_dvd (n : ℤ) : 7*(n : ZMod 49) = 0 ↔ (7 : ℤ) ∣ n := by
  rw [show 7*(n : ZMod 49) = ((7*n : ℤ) : ZMod 49) by simp,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (7*7 : ℤ) ∣ 7*n ↔ _
  exact mul_dvd_mul_iff_left (by decide : (7 : ℤ) ≠ 0)

-- A seventh power modulo 49 is zero or a sixth root of unity.
private theorem seventh (v : ZMod 49) : v^7 = 0 ∨ (v^7)^6 = 1 :=
  (show ∀ t : ZMod 49, t^7 = 0 ∨ (t^7)^6 = 1 by decide +kernel) v

private theorem scaled_seventh {x v : ZMod 49} {e : ℕ} (he : e = 0 ∨ e = 1)
    (hs : x = 41^(6*e)*v^7) :
    (x = 0 ↔ 7*v = 0) ∧ (x = 0 ∨ x^6 = (41^(6*e))^6) := by
  subst x
  rcases he with rfl | rfl <;> revert v <;> decide +kernel

private theorem axis {x : ZMod 49} {e : ℕ} (he : e = 0 ∨ e = 1)
    (hx : 7*x ≠ 0) (hc : x^41 = 0 ∨ (x^41)^6 = 1)
    (hs : x = 0 ∨ x^6 = (41^(6*e))^6) : e = 0 ∧ x ≠ 0 := by
  have hn : x ≠ 0 := by
    rintro rfl
    simp at hx
  refine ⟨he.resolve_right ?_, hn⟩
  rintro rfl
  have test : ∀ t : ZMod 49, 7*t ≠ 0 → (t^41 = 0 ∨ (t^41)^6 = 1) →
      t^6 ≠ (41^6)^6 := by decide +kernel
  exact test x hx hc (hs.resolve_left hn)

private theorem diagonal {x : ZMod 49} {e : ℕ} (he : e = 0 ∨ e = 1)
    (hx : 7*x ≠ 0) (hc : x^41+x^41 = 0 ∨ (x^41+x^41)^6 = 1)
    (hs : x+x = 0 ∨ (x+x)^6 = (41^(6*e))^6) : False := by
  have test : ∀ t : ZMod 49, 7*t ≠ 0 → (t^41+t^41 = 0 ∨ (t^41+t^41)^6 = 1) →
      ¬ (t+t = 0 ∨ (t+t)^6 = 1 ∨ (t+t)^6 = (41^6)^6) := by decide +kernel
  apply test x hx hc
  rcases hs with hz | hs
  · exact Or.inl hz
  right
  rcases he with rfl | rfl
  · left
    simpa using hs
  · exact Or.inr hs

private theorem residue_branches {x y z v : ZMod 49} {e : ℕ}
    (hp : 7*x ≠ 0 ∨ 7*y ≠ 0) (he : e = 0 ∨ e = 1)
    (heq : x^41 + y^41 = z^7) (hs : x+y = 41^(6*e)*v^7)
    (hf : crossDifference x y = 0) :
    (e = 0 ∧ x*y = 0 ∧ 7*v ≠ 0) ∨ (x+y = 0 ∧ 7*v = 0 ∧ 7*(x*y) ≠ 0) := by
  have hc : x^41+y^41 = 0 ∨ (x^41+y^41)^6 = 1 := by
    rw [heq]
    exact seventh z
  obtain ⟨hv, ht⟩ := scaled_seventh he hs
  rcases slope hp hf with rfl | rfl | rfl | hneg
  · simp only [mul_zero, zero_pow (by decide : 41 ≠ 0), zero_add, ne_eq,
      not_true_eq_false, false_or] at hp hc hv ht
    obtain ⟨h, hn⟩ := axis he hp hc ht
    exact Or.inl ⟨h, zero_mul _, mt hv.mpr hn⟩
  · simp only [mul_zero, zero_pow (by decide : 41 ≠ 0), add_zero, ne_eq,
      not_true_eq_false, or_false] at hp hc hv ht
    obtain ⟨h, hn⟩ := axis he hp hc ht
    exact Or.inl ⟨h, mul_zero _, mt hv.mpr hn⟩
  · exact (diagonal he (or_self_iff.mp hp) hc ht).elim
  · have test : ∀ t : ZMod 49, 7*t ≠ 0 → 7*(t*(-t)) ≠ 0 := by decide +kernel
    refine Or.inr ⟨hneg, hv.mp hneg, ?_⟩
    rw [eq_neg_of_add_eq_zero_right hneg] at hp ⊢
    exact test x (by simpa using hp)

/-- Given the sum factorization and the Frobenius congruence, a coprime
solution has either an unramified axis or a sum divisible by 49. -/
theorem integer_branches {a b c u : ℤ} {e : ℕ} (hab : IsCoprime a b)
    (he : e = 0 ∨ e = 1) (heq : a^41 + b^41 = c^7)
    (hs : a+b = 41^(6*e)*u^7) (hf : crossDifference (a : ZMod 49) b = 0) :
    (e = 0 ∧ (49 : ℤ) ∣ a*b ∧ ¬ (7 : ℤ) ∣ u) ∨
    ((49 : ℤ) ∣ a+b ∧ (7 : ℤ) ∣ u ∧ ¬ (7 : ℤ) ∣ a*b) := by
  have hp : 7*(a : ZMod 49) ≠ 0 ∨ 7*(b : ZMod 49) ≠ 0 := by
    let : Fact (1 < (7 : ℕ)) := ⟨by decide⟩
    have h : IsCoprime (a : ZMod 7) (b : ZMod 7) := hab.intCast
    simpa only [ne_eq, seven_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat] using
      h.ne_zero_or_ne_zero
  have eq49 := congrArg (fun t : ℤ => (t : ZMod 49)) heq
  have sum49 := congrArg (fun t : ℤ => (t : ZMod 49)) hs
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at eq49 sum49
  have h := residue_branches hp he eq49 sum49 hf
  rw [← Int.cast_mul, ← Int.cast_add] at h
  simpa only [ne_eq, seven_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat] using h

#print axioms slope
#print axioms integer_branches

end Proofs.Beal.FortyOneSlope
