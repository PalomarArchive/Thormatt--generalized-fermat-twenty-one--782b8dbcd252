module

public import Proofs.Beal.FortyOneWittPoints
import all Proofs.Beal.FortyOneWittPoints
public import Proofs.Beal.FortyOneBases
import Mathlib.Tactic

/-! # The translated local parameter at infinity for the septic curves

The residue of the scaled ordinate selects the sign of the inverse square
root. The resulting parameter has the same exact depth as the integral
denominator, and its leading coefficient is in the prime field.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneInfinity

open FortyOneWitt (K W residue residue_zero)
open FortyOneFields (integerFrob)
open FortyOneCharacter (Branch)
open FortyOneWittPoints (beta origin S radicand origin_fixed S_unique)
open FortyOneRealFactor (O)
open FortyOneBases (wittMap wittMap_fixed)
noncomputable section
set_option maxRecDepth 6000

theorem integer_depth {u : ℤ} (hu : u ≠ 0) (h7 : (7:ℤ) ∣ u) :
    ∃ (m : ℕ) (r : W), 1 ≤ m ∧ (u:W) = 7^m * r ∧
      (residue r)^6 = 1 ∧ integerFrob r = r := by
  have finite : FiniteMultiplicity (7:ℤ) u := Int.finiteMultiplicity_iff.mpr ⟨by decide, hu⟩
  obtain ⟨v,hv,hn⟩ := finite.exists_eq_pow_mul_and_not_dvd
  have h : (7:ℤ)^1 ∣ u := by simpa only [pow_one] using h7
  refine ⟨_,(v:W), finite.pow_dvd_iff_le_multiplicity.mp h, ?_, ?_, map_intCast _ _⟩
  · simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using congrArg (Int.cast (R:=W)) hv
  · have nz : (v:ZMod 7) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd v 7).mp hn
    have unit : (v:ZMod 7)^6 = 1 := ZMod.pow_card_sub_one_eq_one nz
    rw [map_intCast]
    simpa only [map_intCast, map_pow, map_one] using congrArg (algebraMap (ZMod 7) K) unit

/-- Lift the inverse square root of the translated numerator in the
residue class selected by the ordinate. Multiplying by the tenth power
first makes the Hensel problem have initial value one. -/
theorem inverse_square {v y : W} (fv : integerFrob v = v) (fy : integerFrob y = y)
    (hr : residue v = (residue y)^2) (hy : (residue y)^6 = 1) :
    ∃ s : W, v * s^2 = 1 ∧ residue s = (residue y)^5 ∧ integerFrob s = s := by
  have hd : residue (v*y^10) = 1 := by
    rw [map_mul, map_pow, hr, ← pow_add]
    change (residue y)^(6*2) = 1
    rw [pow_mul, hy, one_pow]
  obtain ⟨a,⟨ha,ra⟩,unique⟩ := FortyOneWittPoints.hensel_square _ hd
  have fa : integerFrob a = a := by
    apply unique
    constructor
    · rw [← map_pow, ha, map_mul, map_pow, fv, fy]
    · change FortyOneSamples.j (residue a) = 1
      rw [ra, map_one]
  have ua : IsUnit a := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    change residue a ≠ 0
    rw [ra]
    exact one_ne_zero
  let s := y^5 * (↑ua.unit⁻¹ : W)
  have hs : s*a = y^5 := by
    dsimp only [s]
    rw [mul_assoc, show (↑ua.unit⁻¹ : W)*a = 1 from ua.unit.inv_mul, mul_one]
  refine ⟨s, ?_, ?_, ?_⟩
  · apply (ua.pow 2).mul_right_cancel
    rw [mul_assoc, ← mul_pow, hs, ← pow_mul, one_mul, ha]
  · simpa only [map_mul, map_pow, ra, mul_one] using congrArg residue hs
  · have f := congrArg integerFrob hs
    rw [map_mul, map_pow, fa, fy] at f
    exact ua.mul_right_cancel (f.trans hs.symm)

/-- The parameter of a point at infinity with integral scaled coordinates.
The two identities are integral even when seven divides the denominator. -/
theorem parameter (b : Branch) {x y : W} {u : ℤ}
    (fx : integerFrob x = x) (fy : integerFrob y = y)
    (hu : u ≠ 0) (h7 : (7:ℤ) ∣ u)
    (curve : y^2 = x^7 + beta b ^ 2 * (u:W)^14) (hy : (residue y)^6 = 1) :
    ∃ (m : ℕ) (r t : W), 1 ≤ m ∧ t = 7^m * r ∧ (residue r)^6 = 1 ∧
      integerFrob t = t ∧ t ≠ 0 ∧ (x - origin b * (u:W)^2)*t^2 = (u:W)^2 ∧
      y*t^7 = (u:W)^7 * S b t := by
  have ru : residue (u:W) = 0 := by
    apply (residue_zero _).mpr
    obtain ⟨d,hd⟩ := h7
    rw [hd, Int.cast_mul, Int.cast_ofNat]
    exact dvd_mul_right _ _
  have rx : residue x = (residue y)^2 := by
    have red := congrArg residue curve
    simp only [map_add, map_mul, map_pow, ru, zero_pow (by decide : 14 ≠ 0),
      mul_zero, add_zero] at red
    apply (frobenius K 7).injective
    rw [frobenius_def, frobenius_def, pow_right_comm (residue y) 2 7,
      show residue y ^ 7 = residue y by rw [pow_succ, hy, one_mul]]
    exact red.symm
  let v := x - origin b * (u:W)^2
  have fv : integerFrob v = v := by
    simp only [v, map_sub, map_mul, map_pow, map_intCast, fx, origin_fixed]
  have rv : residue v = (residue y)^2 := by
    simp only [v, map_sub, map_mul, map_pow, ru, zero_pow (by decide : 2 ≠ 0),
      mul_zero, sub_zero, rx]
  obtain ⟨s,hs,rs,fs⟩ := inverse_square fv fy rv hy
  let t := (u:W)*s
  have xt : x*s^2 = 1 + origin b * t^2 := by
    dsimp only [v] at hs
    dsimp only [t]
    linear_combination hs
  have yt : y*s^7 = S b t := by
    apply S_unique
    · rw [radicand, ← xt, mul_pow, curve]
      dsimp only [t]
      ring
    · rw [map_mul, map_pow, rs, ← pow_mul, ← pow_succ' (residue y)]
      change (residue y)^(6*6) = 1
      rw [pow_mul, hy, one_pow]
  obtain ⟨m,q,hm,hq,rq,_⟩ := integer_depth hu h7
  refine ⟨m,q*s,t,hm,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [t]
    rw [hq, mul_assoc]
  · rw [map_mul, mul_pow, rq, rs, pow_right_comm (residue y) 5 6, hy, one_pow, mul_one]
  · simp only [t, map_mul, map_intCast, fs]
  · apply mul_ne_zero (Int.cast_ne_zero.mpr hu)
    intro hz
    simp [hz] at hs
  · change v * ((u:W)*s)^2 = (u:W)^2
    rw [mul_pow, mul_left_comm, hs, mul_one]
  · rw [← yt]
    dsimp only [t]
    ring

theorem parameter_real (b : Branch) {x y : O} {u : ℤ}
    (hu : u ≠ 0) (h7 : (7:ℤ) ∣ u)
    (curve : wittMap y ^ 2 = wittMap x ^ 7 + beta b ^ 2 * (u:W)^14)
    (hy : (residue (wittMap y))^6 = 1) :
    ∃ (m : ℕ) (r t : W), 1 ≤ m ∧ t = 7^m * r ∧ (residue r)^6 = 1 ∧
      integerFrob t = t ∧ t ≠ 0 ∧ (wittMap x - origin b * (u:W)^2)*t^2 = (u:W)^2 ∧
      wittMap y * t^7 = (u:W)^7 * S b t :=
  parameter b (wittMap_fixed x) (wittMap_fixed y) hu h7 curve hy

#print axioms integer_depth
#print axioms inverse_square
#print axioms parameter
#print axioms parameter_real

end
end Proofs.Beal.FortyOneInfinity
