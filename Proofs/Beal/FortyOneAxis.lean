module

public import Proofs.Beal.FortyOneInfinity
import Mathlib.Tactic

/-! # The first parameter difference on the axis

Taking the seventh root costs one power of seven. We then compare the
two translated parameters by factoring their difference of squares,
and evaluate all three tangent coordinates with the same scalar.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneAxis

open FortyOneWitt (K W residue residue_zero)
open FortyOneFields (integerFrob)
open FortyOneCharacter (Branch)
open FortyOneWittPoints (gamma beta origin S radicand origin_fixed S_unique S_spec)
open FortyOneTangents (tangent)
noncomputable section
set_option maxRecDepth 6000

private theorem two_ne : (2:K) ≠ 0 := fun h =>
  (by decide : ¬7 ∣ 2) ((CharP.cast_eq_zero_iff _ 7 2).mp h)

private theorem lift_unit {a : W} (h : residue a ≠ 0) : IsUnit a :=
  WittVector.isUnit_of_coeff_zero_ne_zero a h

/-- Extract the linear term of the septic root near one. -/
theorem seventh_difference {δ v c : W} {m : ℕ} (depth : v^7 = 1 - δ*7^(m+1)*c) :
    ∃ w : W, v-1 = 7^m*w ∧ residue w = -residue δ * residue c := by
  have hv : residue v = 1 := by
    apply (frobenius K 7).injective
    rw [frobenius_def, map_one, ← map_pow, depth]
    rw [map_sub, map_mul, map_mul, map_pow, map_ofNat, map_one,
      show (7:K) = 0 from CharP.cast_eq_zero K 7, zero_pow (Nat.succ_ne_zero m),
      mul_zero, zero_mul, sub_zero]
  have small : (7:W) ∣ v-1 := (residue_zero _).mp (by rw [map_sub, map_one, hv, sub_self])
  obtain ⟨j,hj⟩ := small
  have shifted : v = 1 + 7*j := by linear_combination hj
  let A : W := 1 + 7*(3*j + 35*j^2 + 245*j^3 + 1029*j^4 + 2401*j^5 + 2401*j^6)
  have ra : residue A = 1 := by
    dsimp only [A]
    rw [map_add, map_mul, map_one, map_ofNat, show (7:K) = 0 from CharP.cast_eq_zero K 7,
      zero_mul, add_zero]
  have fact : v^7 - 1 = 7*((v-1)*A) := by rw [shifted]; dsimp only [A]; ring
  have hx : (v-1)*A = 7^m * (-δ*c) := by
    apply mul_left_cancel₀ (show (7:W) ≠ 0 from (WittVector.irreducible 7).ne_zero)
    rw [← fact, depth, pow_succ]
    ring
  obtain ⟨a,ha⟩ := lift_unit (show residue A ≠ 0 by rw [ra]; exact one_ne_zero)
  let w : W := (-δ*c)*(↑a⁻¹:W)
  have hw : w*A = -δ*c := by simp [w, ← ha, mul_assoc]
  refine ⟨w, ?_, ?_⟩
  · apply mul_right_cancel₀ (ha ▸ a.ne_zero)
    rw [hx, mul_assoc, hw]
  · simpa only [map_mul, map_neg, ra, mul_one] using congrArg residue hw

/-- When the ordinate is a unit, the residue-one condition on the
translated square root determines the parameter's sign. -/
theorem point (b : Branch) {X Y : W}
    (fx : integerFrob X = X) (fy : integerFrob Y = Y)
    (hy : residue Y ≠ 0) (curve : Y^2 = X^7 + beta b ^ 2) :
    ∃ t : W, integerFrob t = t ∧ t ≠ 0 ∧ (X-origin b)*t^2 = 1 ∧
      Y*t^7 = S b t ∧ residue Y * (residue t)^7 = 1 := by
  let A := X - origin b
  have fa : integerFrob A = A := by simp only [A, map_sub, fx, origin_fixed]
  have ra : residue A ^ 7 = residue Y ^ 2 := by
    have ho := (residue_zero _).mpr (FortyOneWittPoints.origin_congruent b)
    rw [map_add, map_pow, map_pow] at ho
    rw [← map_pow residue Y, curve, map_add, map_pow, map_pow]
    change frobenius K 7 (residue (X-origin b)) = _
    rw [map_sub residue, map_sub, frobenius_def, frobenius_def]
    linear_combination -ho
  have uy := lift_unit hy
  let z : W := ↑uy.unit⁻¹
  have yz : Y*z = 1 := uy.unit.mul_inv
  have fz : integerFrob z = z := by
    apply uy.mul_left_cancel
    have f := congrArg integerFrob yz
    rw [map_mul, fy, map_one] at f
    exact f.trans yz.symm
  let D := A^7 * z^2
  have fd : integerFrob D = D := by simp only [D, map_mul, map_pow, fa, fz]
  have rd : residue D = (residue 1)^2 := by
    dsimp only [D]
    rw [map_mul, map_pow, map_pow, ra, ← mul_pow, ← map_mul, yz]
  obtain ⟨s,hs,rs,fs⟩ := FortyOneInfinity.inverse_square fd (map_one integerFrob) rd
    (by rw [map_one, one_pow])
  let t := A^3*z*s
  have xt : A*t^2 = 1 := by
    calc
      A*t^2 = D*s^2 := by dsimp only [D,t]; ring
      _ = 1 := hs
  have yt : Y*t^7 = s := by
    calc
      Y*t^7 = (Y*t)*(t^2)^3 := by ring
      _ = (Y*z)*s*(A*t^2)^3 := by unfold t; ring
      _ = s := by rw [xt, yz, one_pow, one_mul, mul_one]
  have ry : residue (Y*t^7) = 1 := by rw [yt, rs, map_one, one_pow]
  refine ⟨t, by simp only [t, map_mul, map_pow, fa, fz, fs], ?_, xt, ?_, ?_⟩
  · intro ht
    simp [ht] at xt
  · have hx : X*t^2 = 1 + origin b * t^2 := by
      dsimp only [A] at xt
      linear_combination xt
    apply S_unique _ _ _ ry
    rw [radicand, ← hx, mul_pow, curve]
    ring
  · rwa [map_mul, map_pow] at ry

/-- The two congruent parameters have a unit sum. This permits exact
division of their difference of squares, even at depth one. -/
theorem difference {δ v c t t₀ : W} {m : ℕ} (depth : v^7 = 1 - δ*7^(m+1)*c)
    (xt : (δ*v-origin .axis)*t^2 = 1) (xt₀ : (δ-origin .axis)*t₀^2 = 1)
    (rt : residue t = residue t₀) (n : residue t₀ ≠ 0) :
    ∃ r : W, t-t₀ = 7^m*r ∧ residue r * 2 = residue δ ^ 2 * residue c * residue t₀ ^ 3 := by
  obtain ⟨w,hw,rw'⟩ := seventh_difference depth
  have us : IsUnit (t+t₀) := by
    apply lift_unit
    rw [map_add, rt, ← two_mul]
    exact mul_ne_zero two_ne n
  have h : (t-t₀)*(t+t₀) = 7^m * (-δ*w*t^2*t₀^2) := by
    calc
      (t-t₀)*(t+t₀) = -δ*(v-1)*t^2*t₀^2 := by
        linear_combination t₀^2 * xt - t^2 * xt₀
      _ = _ := by rw [hw]; ring
  let r := (-δ*w*t^2*t₀^2) * (↑us.unit⁻¹:W)
  have hq : r*(t+t₀) = -δ*w*t^2*t₀^2 := by
    dsimp only [r]
    rw [mul_assoc, show (↑us.unit⁻¹:W)*(t+t₀) = 1 from us.unit.inv_mul, mul_one]
  refine ⟨r, ?_, ?_⟩
  · apply us.mul_right_cancel
    rw [h, mul_assoc _ r, hq]
  · have q := congrArg residue hq
    simp only [map_mul, map_add, map_pow, map_neg, rt, rw'] at q
    apply mul_right_cancel₀ n
    linear_combination q

private theorem moments {d g e c a r : K} (nd : d ≠ 0) (he : e^2 = 1)
    (h : e*d^4*a^7 = 2) (ha : (d + g^2)*a^2 = 1)
    (hr : r*2 = d^2*c*a^3) :
    ∀ i : ℕ, i = 1 ∨ i = 3 ∨ i = 5 →
      r*a^(i-1) = (e*c)*tangent i .axis d g := by
  have last : r*a^4*d^2 = e*c := by
    apply mul_right_cancel₀ two_ne
    calc
      r*a^4*d^2*2 = r*2*a^4*d^2 := by ring
      _ = c * (e^2*d^4*a^7) := by rw [hr, he]; ring
      _ = e*c*2 := by rw [← h]; ring
  rintro i (rfl | rfl | rfl)
  · norm_num [tangent]
    rw [← last]
    field_simp
    linear_combination -r * ((d+g^2)*a^2+1) * ha
  · norm_num [tangent]
    rw [← last]
    field_simp
    linear_combination -r * a^2 * ha
  · norm_num [tangent]
    rw [← last]
    field_simp

/-- The point and its axis reference give a parameter difference with
the three prescribed moments, up to a single prime-field unit. -/
theorem parameter {δ v Y Y₀ ε c : W} {m : ℕ}
    (fδ : integerFrob δ = δ) (fv : integerFrob v = v)
    (fY : integerFrob Y = Y) (fY₀ : integerFrob Y₀ = Y₀)
    (d : residue δ ≠ 0) (e : ε^2 = 1) (y₀ : Y₀*2 = ε*δ^4) (y : residue Y = residue Y₀)
    (curve : Y^2 = (δ*v)^7 + beta .axis ^ 2) (curve₀ : Y₀^2 = δ^7 + beta .axis ^ 2)
    (depth : v^7 = 1 - δ*7^(m+1)*c) (hc : residue c ^ 6 = 1) :
    ∃ (t t₀ r : W) (l : K), t-t₀ = 7^m*r ∧ l^6 = 1 ∧
      integerFrob t = t ∧ integerFrob t₀ = t₀ ∧ t ≠ 0 ∧ t₀ ≠ 0 ∧
      (δ*v-origin .axis)*t^2 = 1 ∧ Y*t^7 = S .axis t ∧
      (δ-origin .axis)*t₀^2 = 1 ∧ Y₀*t₀^7 = S .axis t₀ ∧
      ∀ i : ℕ, i = 1 ∨ i = 3 ∨ i = 5 →
        residue r*(residue t₀)^(i-1) = l*tangent i .axis (residue δ) (residue (gamma .axis)) := by
  have re : residue ε ^ 2 = 1 := by rw [← map_pow, e, map_one]
  have ne : residue ε ≠ 0 := by intro h; simp [h] at re
  have ry := congrArg residue y₀
  rw [map_mul, map_ofNat, map_mul, map_pow] at ry
  have ny : residue Y₀ ≠ 0 := by
    intro h
    rw [h, zero_mul] at ry
    exact mul_ne_zero ne (pow_ne_zero 4 d) ry.symm
  obtain ⟨t,ft,nt,xt,yt,rt⟩ := point .axis (by rw [map_mul, fδ, fv]) fY (y ▸ ny) curve
  obtain ⟨t₀,ft₀,nt₀,xt₀,yt₀,rt₀⟩ := point .axis fδ fY₀ ny curve₀
  have eq : residue t = residue t₀ := by
    rw [y] at rt
    exact (frobenius K 7).injective (mul_left_cancel₀ ny (rt.trans rt₀.symm))
  have n : residue t₀ ≠ 0 := by intro h; simp [h] at rt₀
  obtain ⟨r,hr,rr⟩ := difference depth xt xt₀ eq n
  refine ⟨t,t₀,r,residue ε * residue c,hr,?_,ft,ft₀,nt,nt₀,xt,yt,xt₀,yt₀,?_⟩
  · rw [mul_pow, hc, mul_one]
    change residue ε ^ (2*3) = 1
    rw [pow_mul, re, one_pow]
  · apply moments d re _ _ rr
    · rw [← ry, mul_right_comm, rt₀, one_mul]
    · simpa only [origin, map_mul, map_add, map_pow, map_one, sub_neg_eq_add]
        using congrArg residue xt₀

#print axioms seventh_difference
#print axioms point
#print axioms difference
#print axioms parameter

end
end Proofs.Beal.FortyOneAxis
