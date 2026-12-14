module

public import Proofs.Beal.NinetySevenRationalDescent
import all Proofs.Beal.NinetySevenRationalDescent
import Mathlib.Tactic

/-! # Rational factors and the three genus-three substitutions at (41,41,7)

The integer factorization uses the signed bases directly. The equations of the
curves are written over the trace field, with a separate identity for the
square of the branch parameter in the cyclotomic field.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneBranches

open NinetySevenRationalDescent

private theorem split_cofactor {a b : ℤ} (hab : IsCoprime a b) :
    ∃ (e : ℕ) (V : ℤ), (e = 0 ∨ e = 1) ∧ (e = 1 ↔ (41 : ℤ) ∣ a + b) ∧
      cofactor 41 a b = 41 ^ e * V ∧ IsCoprime (41 ^ e * (a + b)) V := by
  have hp : Prime (41 : ℤ) := by norm_num
  have ha : IsCoprime (a + b) a := by simpa using hab.symm.mul_add_left_left 1
  have common {d : ℤ} (hd : d ∣ a + b) (hv : d ∣ cofactor 41 a b) : d ∣ 41 := by
    have dq := (cofactor_dvd hd).mp hv
    exact (ha.of_isCoprime_of_dvd_left hd).pow_right.dvd_of_dvd_mul_right dq
  by_cases hs : (41 : ℤ) ∣ a + b
  · have hsub : (41 : ℤ) ∣ a - -b := by simpa using hs
    have mult : emultiplicity (41 : ℤ) (cofactor 41 a b) = 1 :=
      emultiplicity_geom_sum₂_eq_one (p := 41) hp (by decide) hsub
        (hp.coprime_iff_not_dvd.mp (ha.of_isCoprime_of_dvd_left hs))
    obtain ⟨V, hV⟩ := (show (41 : ℤ) ∣ cofactor 41 a b from dvd_geom_sum₂_self hsub)
    have copP : IsCoprime (41 : ℤ) V := by
      apply hp.coprime_iff_not_dvd.mpr
      rintro ⟨k, hk⟩
      apply not_pow_dvd_of_emultiplicity_lt
        (show emultiplicity (41 : ℤ) (cofactor 41 a b) < (2 : ℕ) by rw [mult]; decide)
      exact ⟨k, by rw [hV, hk]; ring⟩
    have copS : IsCoprime (a + b) V := by
      apply isRelPrime_iff_isCoprime.mp
      intro d hd hdiv
      exact copP.isUnit_of_dvd' (common hd (hdiv.trans (hV ▸ dvd_mul_left V 41))) hdiv
    exact ⟨1, V, .inr rfl, by simp [hs], by simpa using hV,
      by simpa only [pow_one] using copP.mul_left copS⟩
  · have cop := (hp.coprime_iff_not_dvd.mpr hs).symm
    refine ⟨0, cofactor 41 a b, .inl rfl, by simp [hs], by simp, ?_⟩
    rw [pow_zero, one_mul]
    apply isRelPrime_iff_isCoprime.mp
    exact fun _ hd hv => cop.isUnit_of_dvd' hd (common hd hv)

/-- The ramification indicator and both signed seventh roots are obtained
from the primitive equation, including the exact factorization of c. -/
theorem integer_factors {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a ^ 41 + b ^ 41 = c ^ 7) (hn : a * b * c ≠ 0) :
    IsCoprime a b ∧ ∃ (e : ℕ) (u v : ℤ), (e = 0 ∨ e = 1) ∧
      a + b = 41 ^ (6 * e) * u ^ 7 ∧ (e = 1 ↔ (41 : ℤ) ∣ a + b) ∧
      cofactor 41 a b = 41 ^ e * v ^ 7 ∧ c = 41 ^ e * u * v ∧ u ≠ 0 ∧ v ≠ 0 := by
  have hab := coprime_bases (by decide : 41 ≠ 0) hg he
  obtain ⟨e, V, cases, ram, hV, cop⟩ := split_cofactor hab
  have prod : (41 ^ e * (a + b)) * V = c ^ 7 := by
    rw [← he, ← factor_sum (by decide : Odd 41), hV]
    ring
  obtain ⟨⟨w, hw⟩, v, hv⟩ := Int.eq_pow_of_mul_eq_pow_odd cop (by decide : Odd 7) prod
  have hd : (41 : ℤ) ^ e ∣ w := by
    rcases cases with rfl | rfl
    · simp
    · rw [pow_one] at hw ⊢
      exact (show Prime (41 : ℤ) by norm_num).dvd_of_dvd_pow
        (show (41 : ℤ) ∣ w ^ 7 from ⟨a + b, hw.symm⟩)
  obtain ⟨u, hu⟩ := hd
  have hsum : a + b = 41 ^ (6 * e) * u ^ 7 := by
    apply mul_left_cancel₀ (pow_ne_zero e (by norm_num : (41 : ℤ) ≠ 0))
    rw [hw, hu, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, show e * 7 = e + 6 * e by omega]
  have hc : c = 41 ^ e * u * v := by
    apply (show Odd 7 by decide).pow_injective
    change c ^ 7 = (41 ^ e * u * v) ^ 7
    rw [← prod, hw, hu, hv, mul_pow (41 ^ e * u) v]
  refine ⟨hab, e, u, v, cases, hsum, ram, by rw [hV, hv], hc, ?_, ?_⟩
  · exact fun hz => hn (by rw [hc, hz]; simp)
  · exact fun hz => hn (by rw [hc, hz]; simp)

/-- The rational input for the congruence analysis at 7. -/
theorem sum_factor {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a ^ 41 + b ^ 41 = c ^ 7) (hn : a * b * c ≠ 0) :
    ∃ (e : ℕ) (u : ℤ), (e = 0 ∨ e = 1) ∧ a + b = 41 ^ (6 * e) * u ^ 7 ∧
      (e = 1 ↔ (41 : ℤ) ∣ a + b) := by
  obtain ⟨_, e, u, _, cases, hs, ram, _⟩ := integer_factors hg he hn
  exact ⟨e, u, cases, hs, ram⟩

section Curves

variable {K : Type*} [Field K]

/-- The trace of a primitive root and the bases determine the real factor. -/
def quadratic (t a b : K) : K := a ^ 2 + t * a * b + b ^ 2

/-- The ratio itself need not lie in the trace field. -/
def ratioSquared (t : K) : K := (2 - t - 4) / (2 - t)

theorem delta_ne_zero {z : K} (hz : z ≠ 0) (h1 : z ≠ 1) : 2 - (z + z⁻¹) ≠ 0 := by
  have eq : (2 - (z + z⁻¹)) * z = -(1 - z) ^ 2 := by field_simp; ring
  intro h
  rw [h, zero_mul] at eq
  exact (neg_ne_zero.mpr (pow_ne_zero 2 (sub_ne_zero.mpr h1.symm))) eq.symm

theorem ratio_square {z : K} (hz : z ≠ 0) (h1 : z ≠ 1) :
    ratioSquared (z + z⁻¹) = ((1 + z) / (1 - z)) ^ 2 := by
  unfold ratioSquared
  rw [div_eq_iff (delta_ne_zero hz h1)]
  field_simp [sub_ne_zero.mpr h1.symm]
  ring

private theorem trace_identity {t : K} (hd : 2 - t ≠ 0) (a b : K) :
    (2 - t) * ((a - b) ^ 2 - ratioSquared t * (a + b) ^ 2) = 4 * quadratic t a b := by
  unfold ratioSquared quadratic
  field_simp
  ring

variable [CharZero K] {t a b u y : K}

/-- The point above an axis, with the unramified rational sum. -/
theorem axis_point (hd : 2 - t ≠ 0) (hu : u ≠ 0)
    (hs : a + b = u ^ 7) (hq : quadratic t a b = y ^ 7) :
    ((2 - t) ^ 4 * (a - b) / (2 * u ^ 7)) ^ 2 =
      ((2 - t) * y / u ^ 2) ^ 7 + ((2 - t) ^ 4 / 2) ^ 2 * ratioSquared t := by
  have h := trace_identity hd a b
  rw [hs, hq] at h
  field_simp
  linear_combination h

/-- Both signs give the reference point on the same genus-three curve. -/
theorem axis_reference (hd : 2 - t ≠ 0) {ε : K} (hε : ε ^ 2 = 1) :
    (ε * (2 - t) ^ 4 / 2) ^ 2 =
      (2 - t) ^ 7 + ((2 - t) ^ 4 / 2) ^ 2 * ratioSquared t := by
  rw [div_pow, mul_pow, hε]
  unfold ratioSquared
  field_simp
  ring

/-- For d = 20 the even exponent k = 6 satisfies kd ≡ 1 modulo seven. -/
theorem unramified_point (hd : 2 - t ≠ 0) (hu : u ≠ 0)
    (hs : a + b = u ^ 7) (hq : 41 ^ 6 * quadratic t a b = (2 - t) * y ^ 7) :
    (41 ^ 3 * (a - b) / (2 * u ^ 7)) ^ 2 =
      (y / u ^ 2) ^ 7 + (41 ^ 3 / 2 : K) ^ 2 * ratioSquared t := by
  have h := trace_identity hd a b
  rw [hs] at h
  field_simp
  apply mul_left_cancel₀ hd
  linear_combination 41 ^ 6 * h + 4 * hq

omit [CharZero K] in
/-- The ramified sum contributes the factor 41⁶ to the branch parameter. -/
theorem ramified_point (hd : 2 - t ≠ 0) (hu : u ≠ 0)
    (hs : a + b = 41 ^ 6 * u ^ 7) (hq : quadratic t a b = (2 - t) * y ^ 7) :
    (64 * (a - b) / u ^ 7) ^ 2 =
      (4 * y / u ^ 2) ^ 7 + (64 * 41 ^ 6 : K) ^ 2 * ratioSquared t := by
  have h := trace_identity hd a b
  rw [hs, hq] at h
  field_simp
  apply mul_left_cancel₀ hd
  linear_combination 4096 * h

end Curves

#print axioms integer_factors
#print axioms sum_factor
#print axioms delta_ne_zero
#print axioms ratio_square
#print axioms axis_point
#print axioms axis_reference
#print axioms unramified_point
#print axioms ramified_point

end Proofs.Beal.FortyOneBranches
