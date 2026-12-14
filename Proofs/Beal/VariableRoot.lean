module

public import Proofs.Beal.VariableReverse
public import Proofs.Beal.VariableDigit
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic

/-! # The branch reducing to one and its inverse parameter

The same inverse construction applies to a unit abscissa denominator
and to a denominator divisible by q. The scaled ordinate determines
the sign, even in the latter case.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp
open Polynomial
noncomputable section
set_option maxHeartbeats 800000

variable {R K : Type*} [CommRing R] [Field K] {π : R →+* K}
variable {q g : ℕ} {x d : R} {S : R → R}

theorem residue_two_ne [Fact q.Prime] [CharP K q] (hg : 2*g+1=q) : (2:K) ≠ 0 := by
  have := (Fact.out : q.Prime).two_le
  have h : ((2:ℕ):K) ≠ 0 := fun e =>
    Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((CharP.cast_eq_zero_iff K q 2).mp e)
  simpa using h

variable [IsAdicComplete (Ideal.span {(q:R)}) R]

theorem unit_of_residue (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) {v : R} (h : π v ≠ 0) : IsUnit v := by
  obtain ⟨w,hw⟩ := surj (π v)⁻¹
  have e : (q:R) ∣ v*w - 1 := (ker _).mp (by rw [map_sub,map_mul,hw,mul_inv_cancel₀ h,map_one,sub_self])
  exact isUnit_of_mul_isUnit_left (y:=w) (Ideal.isUnit_of_sub_one_mem_jacobson _
    (IsAdicComplete.le_jacobson (Ideal.span {(q:R)}) (Ideal.mem_span_singleton.mpr e)))

/-- Hensel lifting at 1 uses the inverse (q+1)/2 of 2 modulo q. -/
theorem lift_square_one (hg : 2*g+1=q) {v : R} (h : (q:R) ∣ v-1) :
    ∃ a : R, a^2 = v ∧ (q:R) ∣ a-1 := by
  let I := Ideal.span {(q:R)}
  have h₂ : IsUnit (Ideal.Quotient.mk I (2:R)) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨Ideal.Quotient.mk I (g+1:R),?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    apply Ideal.mem_span_singleton.mpr
    rw [show 2*((g:R)+1)-1 = (q:R) by rw [← hg]; push_cast; ring]
  have val : (X^2-C v).eval 1 ∈ I := by
    rw [eval_sub, eval_pow, eval_X, one_pow, eval_C, ← neg_sub, Ideal.neg_mem_iff]
    exact Ideal.mem_span_singleton.mpr h
  have deriv : IsUnit (Ideal.Quotient.mk I ((derivative (X^2-C v)).eval 1)) := by
    simpa [derivative_X_pow,one_add_one_eq_two,map_ofNat] using h₂
  obtain ⟨a,ha,ra⟩ := HenselianRing.is_henselian (I:=I) _ (monic_X_pow_sub_C v (by decide)) 1 val deriv
  exact ⟨a, by simpa [IsRoot.def,sub_eq_zero] using ha, Ideal.mem_span_singleton.mp ra⟩

variable [Fact q.Prime] [CharP K q]

theorem exists_branch_root (hg : 2*g+1=q)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (hd : (q:R) ∣ x^q+d) :
    ∃ S : R → R, (∀ t, (S t)^2 = (radicand q x d).eval t) ∧
      ∀ t, (q:R) ∣ S t - 1 := by
  have h (t : R) : (q:R) ∣ (radicand q x d).eval t - 1 := by
    simpa only [radicand,map_natCast,map_sub,map_one,coe_evalRingHom] using
      map_dvd (evalRingHom t) (radicand_unit ker hd)
  choose S hs hr using fun t => lift_square_one hg (h t)
  exact ⟨S,hs,hr⟩

theorem branch_unique (hg : 2*g+1=q) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1)
    {t y : R} (hy : y^2 = (radicand q x d).eval t) (ry : π y = 1) : y = S t := by
  have rs : π (S t) = 1 := by
    have h := (ker _).mpr (hr t)
    rwa [map_sub, map_one, sub_eq_zero] at h
  have h : IsUnit (y+S t) := unit_of_residue surj ker (by
    rw [map_add,ry,rs,one_add_one_eq_two]
    exact residue_two_ne hg)
  apply sub_eq_zero.mp
  apply h.mul_left_cancel
  rw [← sq_sub_sq, hy, hs, sub_self, mul_zero]

omit [Fact q.Prime] [CharP K q] in
private theorem normalize_inverse (hg : 2*g+1=q) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) {A Y : R}
    (hy : π Y ≠ 0) (ha : (π A)^q = (π Y)^2) :
    ∃ z : R, A*z^2 = 1 ∧ π Y * (π z)^q = 1 := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (unit_of_residue surj ker hy)
  have hv : π (A^q*u^2) = 1 := by
    rw [map_mul, map_pow, map_pow, ha, ← mul_pow, ← map_mul, hu, map_one, one_pow]
  obtain ⟨w,hw,rw'⟩ := lift_square_one hg
    ((ker (A^q*u^2-1)).mp (by rw [map_sub,hv,map_one,sub_self]))
  have rw : π w = 1 := by
    have h := (ker _).mpr rw'
    rwa [map_sub,map_one,sub_eq_zero] at h
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp (unit_of_residue surj ker (show π w ≠ 0 by rw [rw]; exact one_ne_zero))
  have rv : π v = 1 := by simpa only [map_mul,rw,one_mul,map_one] using congrArg π hv
  let z := A^g*u*v
  have az : A*z^2 = 1 := by
    calc
      A*z^2 = A^(2*g+1)*u^2*v^2 := by
        dsimp only [z]
        rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm g 2, pow_succ']
        ring
      _ = 1 := by rw [hg, ← hw, ← mul_pow, hv, one_pow]
  have yz : Y*z^q = v := by
    calc
      Y*z^q = Y*z*(z^2)^g := by rw [← hg, pow_succ', pow_mul]; ring
      _ = Y*u*v*(A*z^2)^g := by rw [mul_pow]; unfold z; ring
      _ = v := by rw [az,hu,one_pow,one_mul,mul_one]
  exact ⟨z,az,by rw [← map_pow, ← map_mul, yz, rv]⟩

/-- If the scaled ordinate is a unit, the inverse parameter is U*z
for the normalized unit z below. No invertibility of U is required. -/
theorem inverse_parameter (hg : 2*g+1=q) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (hd : (q:R) ∣ x^q+d)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1)
    {A B U : R} (curve : B^2 = A^q+d*U^(2*q)) (hy : π B ≠ 0) :
    ∃ z : R, z ≠ 0 ∧ (A-x*U^2)*z^2 = 1 ∧ B*z^q = S (U*z) ∧ π B * (π z)^q = 1 := by
  have hx := (ker _).mpr hd
  rw [map_add, map_pow, add_eq_zero_iff_eq_neg] at hx
  have ha : (π (A-x*U^2))^q = (π B)^2 := by
    rw [map_sub, sub_pow_char, map_mul, mul_pow, ← map_pow π B, curve,
      map_add, map_mul, map_pow, map_pow, map_pow, ← pow_mul, hx]
    ring
  obtain ⟨z,hz,rz⟩ := normalize_inverse hg surj ker hy ha
  refine ⟨z,?_,hz,?_,rz⟩
  · rintro rfl
    have : Nontrivial R := surj.nontrivial
    simp at hz
  have eq : A*z^2 = 1+x*(U*z)^2 := by linear_combination hz
  apply branch_unique hg surj ker hs hr _ (by rw [map_mul,map_pow,rz])
  simp only [radicand, eval_add, eval_pow, eval_one, eval_mul, eval_C, eval_X, ← eq]
  rw [mul_pow, curve, mul_pow, mul_pow, ← pow_mul z q 2, Nat.mul_comm q 2, pow_mul z 2 q]
  ring

#print axioms lift_square_one
#print axioms exists_branch_root
#print axioms branch_unique
#print axioms inverse_parameter
end
end Proofs.Beal.VariableCusp
