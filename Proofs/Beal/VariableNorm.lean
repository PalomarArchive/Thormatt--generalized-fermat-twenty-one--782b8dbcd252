module

public import Proofs.Beal.VariableLimits
import Mathlib.Tactic

/-! # From congruences to a polynomial norm for odd q

At each precision reflection gives the conjugate factor. Since q is odd,
two approximations to the same square root reducing to one agree to that
precision. Division by a monic polynomial and separatedness then give
the exact norm over the coefficient ring. Primality is unnecessary.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp

open Polynomial
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
variable {R : Type*} [CommRing R]

/-- Factorization on the branch reducing to one at every precision. -/
def Exact (q : ℕ) (G D P Q : R[X]) : Prop :=
  ∀ m : ℕ, ∃ S V : R[X], Root q G S (m+1) ∧ (q:R[X]) ∣ V-1 ∧
    (q:R[X])^(m+1) ∣ D*V-(P+S*Q)

variable {G D P Q U S V L : R[X]} {q n a : ℕ}

/-- The sum of two elements reducing to one is coprime to every power of q. -/
private theorem sum_coprime {x y : R} (hq : Odd q)
    (hx : (q:R) ∣ x-1) (hy : (q:R) ∣ y-1) : IsCoprime ((q:R)^a) (x+y) := by
  obtain ⟨r,hr⟩ := hq
  have h : (q:R) = 2*(r:R)+1 := by rw [hr]; push_cast; rfl
  obtain ⟨b,hb⟩ := hx
  obtain ⟨c,hc⟩ := hy
  apply IsCoprime.pow_left
  refine ⟨1+r*(b+c), -(r:R), ?_⟩
  linear_combination h - r*hb - r*hc

private theorem cancel_monic (hm : L.Monic) (h : (q:R[X])^a ∣ L*U) :
    (q:R[X])^a ∣ U := by
  rw [← poly_reduction_zero] at h ⊢
  rw [map_mul] at h
  have hl : (red (reduction q a) L).Monic := hm.map _
  exact mem_nonZeroDivisors_iff_left.mp hl.mem_nonZeroDivisors _ h

private abbrev flip : R[X] →ₐ[R] R[X] := aeval (-X : R[X])

private theorem flip_apply (P : R[X]) : flip P = P.comp (-X) := rfl

private theorem flip_unit (h : (q:R[X]) ∣ V-1) : (q:R[X]) ∣ flip V - 1 := by
  simpa only [map_natCast,map_sub,map_one] using map_dvd flip h

private theorem reflected_root (hq : Odd q) (hs : Root q G S a) (he : G.comp (-X) = G) :
    (q:R[X])^a ∣ flip S - S := by
  have h := map_dvd flip hs.square
  rw [map_pow, map_natCast, map_sub, map_pow, flip_apply G, he] at h
  have diff : (q:R[X])^a ∣ (flip S + S)*(flip S - S) := by
    rw [← sq_sub_sq, ← sub_sub_sub_cancel_right _ _ G]
    exact dvd_sub h hs.square
  exact (sum_coprime hq (flip_unit hs.unit) hs.unit).dvd_of_dvd_mul_left diff

private theorem Fits.flip_eq (h : Fits n a P) :
    flip P = (-1)^(n+a) * P := by
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he : i%2 = (n+a)%2 := by
    have := h i (mem_support_iff.mp hi)
    omega
  have e : (-1:R[X])^i = (-1)^(n+a) := by
    rw [neg_one_pow_eq_pow_mod_two, he, ← neg_one_pow_eq_pow_mod_two]
  have hc (x : R) : flip (C x) = C x := C_comp
  have hx : flip (X : R[X]) = -X := X_comp
  rw [map_mul, map_pow, hc, hx, neg_pow, e]
  ring

private theorem sign_sq (n : ℕ) : ((-1:R[X])^n)^2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]

private theorem norm_digit (hq : Odd q) (s : Root q G S a) (sh : Shape q n P Q)
    (he : G.comp (-X) = G) (eq : (q:R[X])^a ∣ D*V-(P+S*Q)) :
    (q:R[X])^a ∣ P^2-G*Q^2 - D*((-1)^n*flip D)*(V*flip V) := by
  have hP : flip P = (-1)^n * P := sh.1.flip_eq
  have hQ : flip Q = -((-1)^n * Q) := by
    rw [sh.2.flip_eq, pow_add, show (-1:R[X])^q = -1 from hq.neg_one_pow]
    ring
  have h := map_dvd flip eq
  rw [map_pow, map_natCast, map_sub, map_mul, map_add, map_mul, hP, hQ] at h
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc⟩ := reflected_root hq s he
  have neg : (q:R[X])^a ∣ (-1)^n*flip D*flip V - (P-S*Q) := by
    refine ⟨(-1)^n*b-c*Q, ?_⟩
    linear_combination (-1)^n * hb - Q*hc + (P-flip S*Q)*sign_sq (R:=R) n
  obtain ⟨A,hA⟩ := eq
  obtain ⟨B,hB⟩ := neg
  obtain ⟨T,hT⟩ := s.square
  refine ⟨Q^2*T - A*((-1)^n*flip D*flip V) - (P+S*Q)*B, ?_⟩
  linear_combination Q^2*hT - ((-1)^n*flip D*flip V)*hA - (P+S*Q)*hB

private theorem norm_degree [Nontrivial R] (sh : Shape q n P Q) (hg : G.natDegree ≤ 2*q) :
    (P^2-G*Q^2).natDegree ≤ n+n := by
  apply (natDegree_sub_le _ _).trans
  refine max_le ?_ ?_
  · apply natDegree_pow_le.trans
    have := sh.1.degree
    omega
  · by_cases h : Q = 0
    · simp [h]
    have hq := sh.2 _ (leadingCoeff_ne_zero.mpr h)
    apply (natDegree_mul_le).trans
    apply (Nat.add_le_add_left natDegree_pow_le _).trans
    omega

section Complete
variable [IsAdicComplete (Ideal.span {(q:R)}) R]

private theorem unit_of_congr {x : R} (h : (q:R) ∣ x-1) : IsUnit x :=
  Ideal.isUnit_of_sub_one_mem_jacobson x
    (IsAdicComplete.le_jacobson (Ideal.span {(q:R)}) (Ideal.mem_span_singleton.mpr h))

private theorem monic_factor [Nontrivial R] {N A : R[X]} (hm : A.Monic)
    (hd : N.natDegree ≤ A.natDegree)
    (h : ∀ m : ℕ, ∃ B : R[X], (q:R[X]) ∣ B-1 ∧ (q:R[X])^(m+1) ∣ N-A*B) :
    ∃ u : R, IsUnit u ∧ N = C u * A := by
  have dvd : A ∣ N := by
    apply (mem_ker_modByMonic hm).mp
    rw [LinearMap.mem_ker]
    apply poly_separated (q:=q)
    intro m
    obtain ⟨B,_,T,hT⟩ := h m
    have eq : N-A*B = ((q:R)^(m+1)) • T := by
      rw [smul_eq_C_mul, map_pow, map_natCast, hT]
    have eb : modByMonicHom A (A*B) = 0 := (modByMonic_eq_zero_iff_dvd hm).mpr (dvd_mul_right _ _)
    have e := congrArg (modByMonicHom A) eq
    rw [map_sub, eb, sub_zero, map_smul, smul_eq_C_mul, map_pow, map_natCast] at e
    exact ⟨_,e⟩
  obtain ⟨B,hB⟩ := dvd
  have rb : (q:R[X])^1 ∣ B-1 := by
    obtain ⟨B₀,h₀,h₁⟩ := h 0
    rw [hB, ← mul_sub] at h₁
    have div := cancel_monic hm h₁
    rw [pow_one] at div ⊢
    simpa using dvd_add div h₀
  have unit : IsUnit (B.coeff 0) := by
    apply unit_of_congr (q:=q)
    simpa using (poly_pow_dvd_iff _ _ _).mp rb 0
  have nb : B ≠ 0 := by rintro rfl; simp at unit
  rw [hB, hm.natDegree_mul' nb] at hd
  have eq := eq_C_of_natDegree_eq_zero (p := B) (by omega)
  exact ⟨B.coeff 0, unit, by rw [hB, ← eq, mul_comm]⟩

/-- The conjugate product is the norm polynomial, up to a constant unit. -/
theorem Exact.norm [Nontrivial R] (e : Exact q G D P Q) (hq : Odd q)
    (sh : Shape q n P Q) (hm : D.Monic)
    (hd : D.natDegree = n) (he : G.comp (-X) = G) (hg : G.natDegree ≤ 2*q) :
    ∃ u : R, IsUnit u ∧ P^2-G*Q^2 = C u*D*D.comp (-X) := by
  let A := D*((-1)^n * flip D)
  have hc : ((-1)^n * flip D).Monic := by
    rw [← hd]
    exact hm.neg_one_pow_natDegree_mul_comp_neg_X
  have ha : A.Monic := hm.mul hc
  have da : A.natDegree = n+n := by
    unfold A
    rw [hm.natDegree_mul hc, flip_apply, mul_comm ((-1:R[X])^n),
      show (-1:R[X])^n = C ((-1:R)^n) by simp, natDegree_mul_C_of_isUnit (isUnit_one.neg.pow _),
      natDegree_eq_of_degree_eq degree_comp_neg_X, hd]
  have lim (m : ℕ) : ∃ B : R[X], (q:R[X]) ∣ B-1 ∧ (q:R[X])^(m+1) ∣ P^2-G*Q^2-A*B := by
    obtain ⟨S,V,s,hv,eq⟩ := e m
    exact ⟨V*flip V, unit_mul hv (flip_unit hv), norm_digit hq s sh he eq⟩
  obtain ⟨u, hu, eq⟩ := monic_factor ha ((norm_degree sh hg).trans_eq da.symm) lim
  refine ⟨u*(-1)^n, hu.mul (isUnit_one.neg.pow _), ?_⟩
  rw [eq, map_mul, map_pow, map_neg, map_one]
  unfold A
  rw [flip_apply]
  ring

end Complete

private theorem eval_error {t : R} (h : D.eval t = 0)
    (eq : (q:R[X])^a ∣ D*V-(P+S*Q)) :
    (q:R)^a ∣ P.eval t + S.eval t * Q.eval t := by
  have r := map_dvd (evalRingHom t) eq
  simpa only [map_pow, map_natCast, map_sub, map_mul, map_add, coe_evalRingHom, h,
    zero_mul, zero_sub, dvd_neg] using r

private theorem eval_residue (h : (q:R[X]) ∣ S-1) (t : R) : (q:R) ∣ S.eval t - 1 := by
  simpa only [map_natCast, map_sub, map_one, coe_evalRingHom] using map_dvd (evalRingHom t) h

/-- Evaluation at a parameter uses the square root whose residue is one.
The polynomial multiplier is a unit at every integral parameter. -/
theorem Exact.eval_iff [IsAdicComplete (Ideal.span {(q:R)}) R]
    (e : Exact q G D P Q) (hq : Odd q) {t s : R} (hs : s^2 = G.eval t)
    (hr : (q:R) ∣ s-1) : D.eval t = 0 ↔ P.eval t + s*Q.eval t = 0 := by
  have approx (m : ℕ) : ∃ v : R, IsUnit v ∧
      (q:R)^(m+1) ∣ D.eval t*v - (P.eval t + s*Q.eval t) := by
    obtain ⟨S,V,r,v,h⟩ := e m
    have hu : IsUnit (V.eval t) := unit_of_congr (eval_residue v t)
    have hc : (q:R)^(m+1) ∣ S.eval t - s := by
      apply (sum_coprime hq (eval_residue r.unit t) hr).dvd_of_dvd_mul_left
      rw [← sq_sub_sq, hs]
      simpa only [map_pow,map_sub,map_natCast,coe_evalRingHom] using map_dvd (evalRingHom t) r.square
    have hv := map_dvd (evalRingHom t) h
    simp only [map_pow,map_natCast,map_mul,map_add,map_sub,coe_evalRingHom] at hv
    refine ⟨V.eval t,hu,?_⟩
    rw [show D.eval t*V.eval t - (P.eval t + s*Q.eval t) =
      D.eval t*V.eval t - (P.eval t + S.eval t*Q.eval t) + (S.eval t-s)*Q.eval t by ring]
    exact dvd_add hv (dvd_mul_of_dvd_left hc _)
  constructor
  · intro h
    apply separated (q:=q)
    intro m
    obtain ⟨v,_,hv⟩ := approx m
    simpa only [h,zero_mul,zero_sub,dvd_neg] using hv
  · intro h
    apply separated (q:=q)
    intro m
    obtain ⟨v,u,hv⟩ := approx m
    rw [h, sub_zero, u.dvd_mul_right] at hv
    exact hv

private theorem eval_flip (P : R[X]) (t : R) : (flip P).eval t = P.eval (-t) := by
  rw [flip_apply,eval_comp,eval_neg,eval_X]

/-- At a pair of opposite parameters both components vanish. The argument
includes the coincident pair at zero and uses only the residue of S. -/
theorem Exact.vanish [IsHausdorff (Ideal.span {(q:R)}) R]
    (e : Exact q G D P Q) (hq : Odd q) (sh : Shape q n P Q) {t : R}
    (hp : D.eval t = 0) (hm : D.eval (-t) = 0) : P.eval t = 0 ∧ Q.eval t = 0 := by
  have hP : P.eval (-t) = (-1)^n * P.eval t := by
    rw [← eval_flip, sh.1.flip_eq, eval_mul, eval_pow, eval_neg, eval_one, Nat.add_zero]
  have hQ : Q.eval (-t) = -((-1)^n * Q.eval t) := by
    rw [← eval_flip, sh.2.flip_eq, eval_mul, eval_pow, eval_neg, eval_one, pow_add,
      show (-1:R)^q = -1 from hq.neg_one_pow]
    ring
  have hzero : Q.eval t = 0 := by
    apply separated (q:=q)
    intro m
    obtain ⟨s,v,hs,_,eq⟩ := e m
    have h₁ := eval_error hp eq
    have h₂ := eval_error hm eq
    rw [hP,hQ,show (-1:R)^n * P.eval t + s.eval (-t) * -((-1)^n * Q.eval t) =
      (-1)^n * (P.eval t - s.eval (-t)*Q.eval t) by ring,
      (isUnit_one.neg.pow n).dvd_mul_left] at h₂
    apply (sum_coprime hq (eval_residue hs.unit t)
      (eval_residue hs.unit (-t))).dvd_of_dvd_mul_left
    rw [show (s.eval t + s.eval (-t))*Q.eval t =
      (P.eval t + s.eval t*Q.eval t) - (P.eval t - s.eval (-t)*Q.eval t) by ring]
    exact dvd_sub h₁ h₂
  refine ⟨separated (q:=q) fun m => ?_,hzero⟩
  obtain ⟨_,_,_,_,eq⟩ := e m
  simpa only [hzero,mul_zero,add_zero] using eval_error hp eq

theorem Exact.cancel (e : Exact q G (L*D) (L*P) (L*Q)) (hm : L.Monic) :
    Exact q G D P Q := by
  intro m
  obtain ⟨S,V,s,v,h⟩ := e m
  refine ⟨S,V,s,v,cancel_monic hm ?_⟩
  rw [show L * (D*V - (P+S*Q)) = L*D*V - (L*P+S*(L*Q)) by ring]
  exact h

private theorem Fits.cancel_X (h : Fits (n+1) a (X*P)) : Fits n a P := by
  intro i hi
  have := h (i+1) (by rw [coeff_X_mul]; exact hi)
  omega

/-- Remove a zero parameter, representing a copy of the point at infinity. -/
theorem Exact.cancel_zero [IsHausdorff (Ideal.span {(q:R)}) R]
    (e : Exact q G (X*D) P Q) (hq : Odd q) (sh : Shape q (n+1) P Q) :
    ∃ P' Q' : R[X], P = X*P' ∧ Q = X*Q' ∧ Exact q G D P' Q' ∧ Shape q n P' Q' := by
  obtain ⟨p,q⟩ := e.vanish hq sh (t := 0) (by simp) (by simp)
  have dvd {F : R[X]} (h : F.eval 0 = 0) : X ∣ F := by
    simpa using (dvd_iff_isRoot.mpr (show F.IsRoot 0 from h))
  obtain ⟨P',rfl⟩ := dvd p
  obtain ⟨Q',rfl⟩ := dvd q
  exact ⟨P',Q',rfl,rfl,e.cancel monic_X,sh.1.cancel_X,sh.2.cancel_X⟩

private theorem pair_dvd [IsDomain R] [IsHausdorff (Ideal.span {(q:R)}) R]
    (hq : Odd q) {t : R} (ht : t ≠ 0) (hp : P.eval t = 0) (hm : P.eval (-t) = 0) :
    X^2-C (t^2) ∣ P := by
  obtain ⟨p,ep⟩ := dvd_iff_isRoot.mpr (show P.IsRoot t from hp)
  rw [ep,eval_mul,eval_sub,eval_X,eval_C] at hm
  have h : -t - t ≠ 0 := by
    intro e
    apply ht
    apply separated (q:=q)
    intro i
    have h₁ : (q:R) ∣ (1:R)-1 := by simp
    apply (sum_coprime hq h₁ h₁).dvd_of_dvd_mul_left
    rw [show (1+1)*t=0 by linear_combination -e]
    exact dvd_zero _
  have r : X - C (-t) ∣ p := dvd_iff_isRoot.mpr ((mul_eq_zero.mp hm).resolve_left h)
  rw [map_pow, sq_sub_sq, mul_comm (X+C t), ep]
  rw [map_neg,sub_neg_eq_add] at r
  exact mul_dvd_mul_left _ r

private theorem Fits.cancel_pair {c : R} (h : Fits (n+2) a ((X^2-C c)*P)) :
    Fits n a P := by
  intro i hi
  by_contra bad
  have nz (j : ℕ) : P.coeff (i+2*j) ≠ 0 := by
    induction j with
    | zero => simpa using hi
    | succ j ih =>
      intro hh
      have e : ((X^2-C c)*P).coeff (i+2*j+2) ≠ 0 := by
        rw [sub_mul, coeff_sub, coeff_X_pow_mul, coeff_C_mul,
          show i+2*j+2 = i+2*(j+1) by omega, hh, mul_zero, sub_zero]
        exact ih
      have := h _ e
      omega
  exact nz (P.natDegree+1) (coeff_eq_zero_of_natDegree_lt (by omega))

/-- Opposite nonzero parameters are removed together, including one
copy of each when either parameter has higher multiplicity. -/
theorem Exact.cancel_pair [IsDomain R] [IsHausdorff (Ideal.span {(q:R)}) R]
    {t : R} (e : Exact q G ((X-C t)*(X+C t)*D) P Q)
    (hq : Odd q) (sh : Shape q (n+2) P Q) (ht : t ≠ 0) :
    ∃ P' Q' : R[X], P = (X^2-C (t^2))*P' ∧ Q = (X^2-C (t^2))*Q' ∧
      Exact q G D P' Q' ∧ Shape q n P' Q' := by
  obtain ⟨p,q⟩ := e.vanish hq sh (t := t) (by simp) (by simp)
  obtain ⟨p',q'⟩ := e.vanish hq sh (t := -t) (by simp) (by simp)
  obtain ⟨P',rfl⟩ := pair_dvd hq ht p p'
  obtain ⟨Q',rfl⟩ := pair_dvd hq ht q q'
  rw [show (X-C t)*(X+C t) = X^2-C (t^2) by rw [map_pow]; ring] at e
  exact ⟨P',Q',rfl,rfl,e.cancel (monic_X_pow_sub_C _ (by decide)),sh.1.cancel_pair,
    sh.2.cancel_pair⟩

#print axioms Exact.norm
#print axioms Exact.eval_iff
#print axioms Exact.vanish
#print axioms Exact.cancel
#print axioms Exact.cancel_zero
#print axioms Exact.cancel_pair

end
end Proofs.Beal.VariableCusp
