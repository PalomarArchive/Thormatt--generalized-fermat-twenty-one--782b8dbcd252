module

public import Proofs.Beal.VariableRoot
import Mathlib.Tactic

/-! # The first displacement of inverse parameters

The reference at infinity has parameter zero. On the axis the two
abscissae differ by a q-th root near one. Its first digit costs one
power of q, and the difference of inverse squares then gives all g
tangent coordinates with a common prime-field factor.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 850000

variable {R K : Type*} [CommRing R] [Field K] {π : R →+* K}
variable {q g m : ℕ} {x d : R} {S : R → R}

def axisTarget (g : ℕ) (δ x : K) (j : ℕ) : K := (δ-x)^(g-j-1)/δ^(g-1)
def infinityTarget (j : ℕ) : K := if j=0 then 1 else 0

variable [Fact q.Prime] [CharP K q]

theorem prime_residue {n : ℤ} (hn : ¬ (q:ℤ) ∣ n) : (n:K)^(q-1) = 1 := by
  have nz : (n:ZMod q) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd n q).mp hn
  have unit := ZMod.pow_card_sub_one_eq_one nz
  let φ : ZMod q →+* K := ZMod.castHom dvd_rfl K
  simpa only [map_intCast, map_pow, map_one] using congrArg φ unit

theorem integer_depth (π : R →+* K) {u : ℤ} (hu : u ≠ 0) (hq : (q:ℤ) ∣ u) :
    ∃ (m : ℕ) (r : R), 1 ≤ m ∧ (u:R) = q^m*r ∧ (π r)^(q-1) = 1 := by
  have hp := (Fact.out : q.Prime).ne_one
  have finite : FiniteMultiplicity (q:ℤ) u := Int.finiteMultiplicity_iff.mpr ⟨by simpa, hu⟩
  obtain ⟨v,hv,hn⟩ := finite.exists_eq_pow_mul_and_not_dvd
  have h : (q:ℤ)^1 ∣ u := by simpa only [pow_one] using hq
  refine ⟨_,(v:R),finite.pow_dvd_iff_le_multiplicity.mp h,?_,?_⟩
  · simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using congrArg (Int.cast (R:=R)) hv
  · rw [map_intCast]
    exact prime_residue hn

theorem axis_depth (π : R →+* K) {n : ℤ} (hn : n ≠ 0) (hd : (q:ℤ)^2 ∣ n) :
    ∃ (m : ℕ) (r : R), 1 ≤ m ∧ (n:R) = q^(m+1)*r ∧ (π r)^(q-1) = 1 := by
  obtain ⟨v,hv⟩ := hd
  have he : n = q*((q:ℤ)*v) := by rw [hv]; ring
  have nz : (q:ℤ)*v ≠ 0 := fun hz => hn (by rw [he,hz,mul_zero])
  obtain ⟨m,r,hm,hq,rq⟩ := integer_depth π nz (dvd_mul_right (q:ℤ) v)
  exact ⟨m,r,hm,by rw [he, Int.cast_mul, Int.cast_natCast, hq, pow_succ', mul_assoc],rq⟩

private theorem axis_moments (hg : 2*g+1=q) (hgpos : 0<g) {δ x e c a r : K}
    (nd : δ ≠ 0) (he : e^2 = 1) (h : e*δ^(g+1)*a^q = 2)
    (ha : (δ-x)*a^2 = 1) (hr : r*2 = δ^2*c*a^3) :
    ∀ j < g, r*a^(2*j) = (e*c)*axisTarget g δ x j := by
  have last : r*a^(2*(g-1))*δ^(g-1) = e*c := by
    apply mul_right_cancel₀ (residue_two_ne hg)
    calc
      _ = r*2*a^(2*(g-1))*δ^(g-1) := by ring
      _ = c*(e^2*δ^(g+1)*a^q) := by
        rw [hr, he, show g+1 = 2+(g-1) by omega, show q = 3+2*(g-1) by omega,
          pow_add, pow_add]
        ring
      _ = e*c*2 := by rw [← h]; ring
  intro j hj
  rw [axisTarget, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ nd), ← last]
  have eq : a^(2*(g-1))*(δ-x)^(g-j-1) = a^(2*j) := by
    rw [show 2*(g-1) = 2*j+2*(g-j-1) by omega, pow_add, pow_mul a 2 (g-j-1), mul_assoc,
      ← mul_pow, mul_comm (a^2), ha, one_pow, mul_one]
  linear_combination -r*δ^(g-1)*eq

variable [IsDomain R] [CharZero R] [IsAdicComplete (Ideal.span {(q:R)}) R]

/-- Divide a q-th power near one by its exact linear term, using the
geometric sum congruence to see that the remaining factor reduces to one. -/
theorem qth_difference (hg : 2*g+1=q) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) {δ v c : R}
    (depth : v^q = 1 - δ*(q:R)^(m+1)*c) :
    ∃ w : R, v-1 = (q:R)^m*w ∧ π w = -π δ * π c := by
  have hv : π v = 1 := by
    apply (frobenius K q).injective
    rw [frobenius_def, map_one, ← map_pow, depth, map_sub, map_mul, map_mul, map_pow,
      map_natCast, map_one, CharP.cast_eq_zero K q, zero_pow (Nat.succ_ne_zero m),
      mul_zero, zero_mul, sub_zero]
  obtain ⟨j,hj⟩ := (ker (v-1)).mp (by rw [map_sub, hv, map_one, sub_self])
  have shifted : v = 1 + q*j := by linear_combination hj
  obtain ⟨z,hz⟩ := odd_sq_dvd_geom_sum₂_sub (1:R) j (show Odd q from ⟨g,hg.symm⟩)
  rw [← shifted, one_pow, mul_one] at hz
  let A := 1+(q:R)*z
  have ra : π A = 1 := by
    rw [show A = 1+(q:R)*z from rfl, map_add, map_one, map_mul, map_natCast,
      CharP.cast_eq_zero K q, zero_mul, add_zero]
  have fact : v^q - 1 = (q:R)*((v-1)*A) := by
    have he := geom_sum₂_mul v (1:R) q
    rw [one_pow] at he
    unfold A
    linear_combination (v-1)*hz - he
  have hx : (v-1)*A = (q:R)^m * (-δ*c) := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out) : (q:R) ≠ 0)
    rw [← fact, depth, pow_succ]
    ring
  have u := unit_of_residue surj ker (show π A ≠ 0 by rw [ra]; exact one_ne_zero)
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp u
  have hw : (-δ*c*b)*A = -δ*c := by rw [mul_assoc, mul_comm b, hb, mul_one]
  refine ⟨-δ*c*b, ?_, ?_⟩
  · apply u.mul_right_cancel
    rw [hx, mul_assoc, hw]
  · simpa only [map_mul, map_neg, ra, mul_one] using congrArg π hw

private theorem parameter_difference (hg : 2*g+1=q) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) {δ v c t t₀ : R}
    (depth : v^q = 1 - δ*(q:R)^(m+1)*c)
    (xt : (δ*v-x)*t^2 = 1) (xt₀ : (δ-x)*t₀^2 = 1)
    (rt : π t = π t₀) (n : π t₀ ≠ 0) :
    ∃ r : R, t-t₀ = (q:R)^m*r ∧ π r * 2 = π δ ^ 2 * π c * π t₀ ^ 3 := by
  obtain ⟨w,hw,rw'⟩ := qth_difference hg surj ker depth
  have us : IsUnit (t+t₀) := unit_of_residue surj ker (by
    rw [map_add, rt, ← two_mul]
    exact mul_ne_zero (residue_two_ne hg) n)
  have h : (t-t₀)*(t+t₀) = (q:R)^m * (-δ*w*t^2*t₀^2) := by
    calc
      (t-t₀)*(t+t₀) = -δ*(v-1)*t^2*t₀^2 := by linear_combination t₀^2 * xt - t^2 * xt₀
      _ = _ := by rw [hw]; ring
  let r := (-δ*w*t^2*t₀^2) * (↑us.unit⁻¹:R)
  have hq : r*(t+t₀) = -δ*w*t^2*t₀^2 := by
    dsimp only [r]
    rw [mul_assoc, show (↑us.unit⁻¹:R)*(t+t₀) = 1 from us.unit.inv_mul, mul_one]
  refine ⟨r,?_,?_⟩
  · apply us.mul_right_cancel
    rw [h, mul_assoc _ r, hq]
  · have e := congrArg π hq
    simp only [map_mul, map_add, map_pow, map_neg, rt, rw'] at e
    apply mul_right_cancel₀ n
    linear_combination e

/-- On the axis both local parameters are nonzero. Their normalized
difference gives the same prime-field scalar for all g moments. -/
theorem axis_parameter (hg : 2*g+1=q) (hgpos : 0<g) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (hd : (q:R) ∣ x^q+d)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1)
    {δ v Y Y₀ ε c : R} (nd : π δ ≠ 0) (e : ε^2 = 1)
    (y₀ : Y₀*2 = ε*δ^(g+1)) (y : π Y = π Y₀)
    (curve : Y^2 = (δ*v)^q + d) (curve₀ : Y₀^2 = δ^q + d)
    (depth : v^q = 1 - δ*(q:R)^(m+1)*c) (hc : π c ^ (q-1) = 1) :
    ∃ (t t₀ r : R) (l : K), t-t₀ = (q:R)^m*r ∧ l^(q-1) = 1 ∧
      t ≠ 0 ∧ t₀ ≠ 0 ∧ (δ*v-x)*t^2 = 1 ∧ Y*t^q = S t ∧
      (δ-x)*t₀^2 = 1 ∧ Y₀*t₀^q = S t₀ ∧
      ∀ j < g, π r * π t₀^(2*j) = l*axisTarget g (π δ) (π x) j := by
  have re : π ε ^ 2 = 1 := by rw [← map_pow, e, map_one]
  have ne : π ε ≠ 0 := by intro h; simp [h] at re
  have ry := congrArg π y₀
  rw [map_mul, map_ofNat, map_mul, map_pow] at ry
  have ny : π Y₀ ≠ 0 := by
    intro h
    rw [h, zero_mul] at ry
    exact mul_ne_zero ne (pow_ne_zero _ nd) ry.symm
  have point {A B : R} (h : B^2 = A^q+d) (hb : π B ≠ 0) :
      ∃ t : R, t ≠ 0 ∧ (A-x)*t^2 = 1 ∧ B*t^q = S t ∧ π B*(π t)^q=1 := by
    simpa only [one_pow,mul_one,one_mul] using inverse_parameter hg surj ker hd hs hr
      (A:=A) (U:=1) (by simpa only [one_pow,mul_one] using h) hb
  obtain ⟨t,nt,xt,yt,rt⟩ := point curve (y ▸ ny)
  obtain ⟨t₀,nt₀,xt₀,yt₀,rt₀⟩ := point curve₀ ny
  have eq : π t = π t₀ := by
    rw [y] at rt
    exact (frobenius K q).injective (mul_left_cancel₀ ny (rt.trans rt₀.symm))
  have n : π t₀ ≠ 0 := by intro h; rw [h, zero_pow (by omega), mul_zero] at rt₀; exact zero_ne_one rt₀
  obtain ⟨r,diff,rr⟩ := parameter_difference hg surj ker depth xt xt₀ eq n
  refine ⟨t,t₀,r,π ε * π c,diff,?_,nt,nt₀,xt,yt,xt₀,yt₀,?_⟩
  · rw [mul_pow,hc,mul_one,show q-1=2*g by omega,pow_mul,re,one_pow]
  · apply axis_moments hg hgpos nd re _ _ rr
    · rw [← ry, mul_right_comm, rt₀, one_mul]
    · simpa only [map_mul, map_sub, map_pow, map_one] using congrArg π xt₀

/-- At infinity the exact denominator depth gives the order of the
parameter and its residue after division lies in the prime field. -/
theorem infinity_parameter (hg : 2*g+1=q) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (hd : (q:R) ∣ x^q+d)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1)
    {A B : R} {u : ℤ} (hu : u ≠ 0) (hqu : (q:ℤ) ∣ u)
    (curve : B^2 = A^q+d*(u:R)^(2*q)) (hy : π B ^ (q-1) = 1) :
    ∃ (m : ℕ) (r t : R), 1 ≤ m ∧ t = (q:R)^m*r ∧ π r ^ (q-1) = 1 ∧
      t ≠ 0 ∧ (A-x*(u:R)^2)*t^2 = (u:R)^2 ∧ B*t^q = (u:R)^q*S t ∧
      ∀ j < g, π r * π 0^(2*j) = π r * infinityTarget j := by
  have hq := (Fact.out : q.Prime).two_le
  have ny : π B ≠ 0 := by intro h; rw [h, zero_pow (by omega)] at hy; exact zero_ne_one hy
  obtain ⟨z,nz,xz,yz,rz⟩ := inverse_parameter hg surj ker hd hs hr curve ny
  have hz : π z ^ (q-1) = 1 := by
    apply (frobenius K q).injective
    rw [frobenius_def,map_one,pow_right_comm]
    simpa only [mul_pow, hy, one_mul, one_pow] using congrArg (fun a : K => a^(q-1)) rz
  obtain ⟨m,c,hm,uc,rc⟩ := integer_depth π hu hqu
  refine ⟨m,c*z,(u:R)*z,hm,?_,?_,mul_ne_zero (Int.cast_ne_zero.mpr hu) nz,?_,?_,?_⟩
  · rw [uc, mul_assoc]
  · rw [map_mul, mul_pow, rc, hz, one_mul]
  · rw [mul_pow, mul_left_comm, xz, mul_one]
  · rw [mul_pow, mul_left_comm, yz]
  · intro j _
    by_cases hj : j=0
    · simp [hj,infinityTarget]
    · simp [hj,infinityTarget,zero_pow (show 2*j ≠ 0 by omega)]

#print axioms integer_depth
#print axioms qth_difference
#print axioms axis_parameter
#print axioms infinity_parameter
end
end Proofs.Beal.VariableCusp
