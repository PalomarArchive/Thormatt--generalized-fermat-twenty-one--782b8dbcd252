module

public import Proofs.Beal.FortyOneLinearLift
import Mathlib.Tactic

/-! # The exact polynomial norm on the translated septic disk

At each finite precision the reflected factorization supplies the conjugate
factor. Division by the signed monic product and separatedness then give
the norm identity in the Witt polynomial ring. We can remove points at
infinity and pairs of opposite parameters while preserving the approximation.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneCusp

open Polynomial FortyOneWitt FortyOneLimits
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

def Exact (G D P Q : W[X]) : Prop :=
  ∀ m : ℕ, ∃ S V : W[X], Root G S (m+1) ∧ 7 ∣ V-1 ∧
    7^(m+1) ∣ D*V-(P+S*Q)

variable {G D P Q U S V L : W[X]} {n a m : ℕ}

private abbrev flip : W[X] →ₐ[W] W[X] := aeval (-X : W[X])

private theorem flip_apply (P : W[X]) : flip P = P.comp (-X) := rfl

private theorem seven_prime : Prime (7:W[X]) := by
  have h : Prime (7:W) := (WittVector.irreducible 7).prime
  simpa only [map_ofNat] using prime_C_iff.mpr h

private theorem flip_unit (h : (7:W[X]) ∣ V-1) : (7:W[X]) ∣ flip V - 1 := by
  simpa only [map_ofNat,map_sub,map_one] using map_dvd flip h

private theorem red_monic (h : D.Monic) : red D ≠ 0 := (h.map residue).ne_zero

private theorem reflected_root (hs : Root G S a) (he : G.comp (-X) = G) :
    (7:W[X])^a ∣ flip S - S := by
  have h := map_dvd flip hs.square
  rw [map_pow, map_ofNat, map_sub, map_pow, flip_apply G, he] at h
  have diff : (7:W[X])^a ∣ (flip S + S)*(flip S - S) := by
    rw [← sq_sub_sq, ← sub_sub_sub_cancel_right _ _ G]
    exact dvd_sub h hs.square
  apply seven_prime.pow_dvd_of_dvd_mul_left _ _ diff
  intro hdiv
  have eq : red (flip S + S) = 0 := (poly_seven_dvd_iff _).mp hdiv
  rw [map_add, unit_reduction (flip_unit hs.unit), hs.residue, one_add_one_eq_two] at eq
  exact (by decide : ¬7 ∣ 2) ((CharP.cast_eq_zero_iff K[X] 7 2).mp eq)

private theorem Fits.flip_eq (h : Fits n a P) :
    flip P = (-1)^(n+a) * P := by
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he : i%2 = (n+a)%2 := by
    have := h i (mem_support_iff.mp hi)
    omega
  have e : (-1:W[X])^i = (-1)^(n+a) := by
    rw [neg_one_pow_eq_pow_mod_two, he, ← neg_one_pow_eq_pow_mod_two]
  have hc (x : W) : flip (C x) = C x := C_comp
  have hx : flip X = -X := X_comp
  rw [map_mul, map_pow, hc, hx, neg_pow, e]
  ring

private theorem sign_sq (n : ℕ) : ((-1:W[X])^n)^2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]

private theorem norm_digit (s : Root G S a) (sh : Shape n P Q)
    (he : G.comp (-X) = G) (eq : (7:W[X])^a ∣ D*V-(P+S*Q)) :
    (7:W[X])^a ∣ P^2-G*Q^2 - D*((-1)^n*flip D)*(V*flip V) := by
  have hP : flip P = (-1)^n * P := sh.1.flip_eq
  have hQ : flip Q = -((-1)^n * Q) := by
    rw [sh.2.flip_eq, pow_add, show (-1:W[X])^7 = -1 from (by decide : Odd 7).neg_one_pow]
    ring
  have h := map_dvd flip eq
  rw [map_pow, map_ofNat, map_sub, map_mul, map_add, map_mul, hP, hQ] at h
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc⟩ := reflected_root s he
  have neg : (7:W[X])^a ∣ (-1)^n*flip D*flip V - (P-S*Q) := by
    refine ⟨(-1)^n*b-c*Q, ?_⟩
    linear_combination (-1)^n * hb - Q*hc + (P-flip S*Q)*sign_sq n
  obtain ⟨A,hA⟩ := eq
  obtain ⟨B,hB⟩ := neg
  obtain ⟨R,hR⟩ := s.square
  refine ⟨Q^2*R - A*((-1)^n*flip D*flip V) - (P+S*Q)*B, ?_⟩
  linear_combination Q^2*hR - ((-1)^n*flip D*flip V)*hA - (P+S*Q)*hB

private theorem norm_degree (sh : Shape n P Q) (hg : G.natDegree ≤ 14) :
    (P^2-G*Q^2).natDegree ≤ n+n := by
  apply (natDegree_sub_le _ _).trans
  refine max_le ?_ ?_
  · rw [natDegree_pow]
    have := sh.1.degree
    omega
  · by_cases h : Q = 0
    · simp [h]
    have hq := sh.2 _ (leadingCoeff_ne_zero.mpr h)
    apply (natDegree_mul_le).trans
    rw [natDegree_pow]
    omega

private theorem monic_factor {N A : W[X]} (hm : A.Monic)
    (hd : N.natDegree ≤ A.natDegree)
    (h : ∀ m : ℕ, ∃ B : W[X], red B = 1 ∧ (7:W[X])^(m+1) ∣ N-A*B) :
    ∃ u : W, IsUnit u ∧ N = C u * A := by
  have dvd : A ∣ N := by
    apply (mem_ker_modByMonic hm).mp
    rw [LinearMap.mem_ker]
    apply poly_separated
    intro m
    obtain ⟨B,_,T,hT⟩ := h m
    have eq : N-A*B = ((7:W)^(m+1)) • T := by
      rw [smul_eq_C_mul, map_pow, map_ofNat, hT]
    have eb : modByMonicHom A (A*B) = 0 := (modByMonic_eq_zero_iff_dvd hm).mpr (dvd_mul_right _ _)
    have e := congrArg (modByMonicHom A) eq
    rw [map_sub, eb, sub_zero, map_smul, smul_eq_C_mul, map_pow, map_ofNat] at e
    exact ⟨_,e⟩
  obtain ⟨B,hB⟩ := dvd
  have rb : red B = 1 := by
    obtain ⟨B₀,h₀,h₁⟩ := h 0
    rw [pow_one, poly_seven_dvd_iff] at h₁
    change red (N-A*B₀) = 0 at h₁
    rw [map_sub, sub_eq_zero, hB, map_mul, map_mul, h₀] at h₁
    exact mul_left_cancel₀ (red_monic hm) h₁
  have nb : B ≠ 0 := by rintro rfl; simp at rb
  rw [hB, natDegree_mul hm.ne_zero nb] at hd
  have eq := eq_C_of_natDegree_eq_zero (p := B) (by omega)
  refine ⟨B.coeff 0, ?_, by rw [hB, ← eq, mul_comm]⟩
  have res : residue (B.coeff 0) = 1 := by
    change B.map residue = 1 at rb
    rw [← coeff_map, rb]
    simp
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change residue (B.coeff 0) ≠ 0
  rw [res]
  exact one_ne_zero

/-- The conjugate product is the norm polynomial, up to a constant unit. -/
theorem Exact.norm (e : Exact G D P Q) (sh : Shape n P Q) (hm : D.Monic)
    (hd : D.natDegree = n) (he : G.comp (-X) = G) (hg : G.natDegree ≤ 14) :
    ∃ u : W, IsUnit u ∧ P^2-G*Q^2 = C u*D*D.comp (-X) := by
  let A := D*((-1)^n * flip D)
  have hc : ((-1)^n * flip D).Monic := by
    rw [← hd]
    exact hm.neg_one_pow_natDegree_mul_comp_neg_X
  have ha : A.Monic := hm.mul hc
  have da : A.natDegree = n+n := by
    unfold A
    rw [natDegree_mul hm.ne_zero hc.ne_zero, hd, flip_apply,
      natDegree_mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (mt comp_neg_X_eq_zero_iff.mp hm.ne_zero),
      natDegree_pow, natDegree_neg, natDegree_one, natDegree_comp, natDegree_neg, natDegree_X, hd]
    simp
  have lim (m : ℕ) : ∃ B : W[X], red B = 1 ∧ (7:W[X])^(m+1) ∣ P^2-G*Q^2-A*B := by
    obtain ⟨S,V,s,hv,eq⟩ := e m
    refine ⟨V*flip V, ?_, norm_digit s sh he eq⟩
    rw [map_mul, unit_reduction hv, unit_reduction (flip_unit hv), one_mul]
  obtain ⟨u, hu, eq⟩ := monic_factor ha ((norm_degree sh hg).trans_eq da.symm) lim
  refine ⟨u*(-1)^n, hu.mul (isUnit_one.neg.pow _), ?_⟩
  rw [eq, map_mul, map_pow, map_neg, map_one]
  unfold A
  rw [flip_apply]
  ring

private theorem eval_error {t : W} (h : D.eval t = 0)
    (eq : (7:W[X])^a ∣ D*V-(P+S*Q)) :
    (7:W)^a ∣ P.eval t + S.eval t * Q.eval t := by
  have r := map_dvd (evalRingHom t) eq
  simpa only [map_pow, map_ofNat, map_sub, map_mul, map_add, coe_evalRingHom, h,
    zero_mul, zero_sub, dvd_neg] using r

private theorem eval_residue (h : (7:W[X]) ∣ S-1) (t : W) : residue (S.eval t) = 1 := by
  have r := map_dvd (evalRingHom t) h
  rw [map_ofNat, map_sub, map_one, coe_evalRingHom, ← residue_zero, map_sub,
    map_one, sub_eq_zero] at r
  exact r

private theorem unit_sum {x y : W} (hx : residue x = 1) (hy : residue y = 1) :
    IsUnit (x+y) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change residue (x+y) ≠ 0
  rw [map_add, hx, hy, one_add_one_eq_two]
  exact fun hz => (by decide : ¬7 ∣ 2) ((CharP.cast_eq_zero_iff K 7 2).mp hz)

/-- Evaluation at a parameter uses the square root whose residue is one.
The polynomial multiplier is a unit at every integral parameter. -/
theorem Exact.eval_iff (e : Exact G D P Q) {t s : W} (hs : s^2 = G.eval t)
    (hr : residue s = 1) : D.eval t = 0 ↔ P.eval t + s*Q.eval t = 0 := by
  have approx (m : ℕ) : ∃ v : W, IsUnit v ∧
      (7:W)^(m+1) ∣ D.eval t*v - (P.eval t + s*Q.eval t) := by
    obtain ⟨S,V,r,v,h⟩ := e m
    have hu : IsUnit (V.eval t) := by
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      change residue (V.eval t) ≠ 0
      rw [eval_residue v]
      exact one_ne_zero
    have hc : (7:W)^(m+1) ∣ S.eval t - s := by
      apply (unit_sum (eval_residue r.unit t) hr).dvd_mul_left.mp
      rw [← sq_sub_sq, hs]
      simpa only [map_pow,map_sub,map_ofNat,coe_evalRingHom] using map_dvd (evalRingHom t) r.square
    have hv := map_dvd (evalRingHom t) h
    simp only [map_pow,map_ofNat,map_mul,map_add,map_sub,coe_evalRingHom] at hv
    refine ⟨V.eval t,hu,?_⟩
    rw [show D.eval t*V.eval t - (P.eval t + s*Q.eval t) =
      D.eval t*V.eval t - (P.eval t + S.eval t*Q.eval t) + (S.eval t-s)*Q.eval t by ring]
    exact dvd_add hv (dvd_mul_of_dvd_left hc _)
  constructor
  · intro h
    apply separated
    intro m
    obtain ⟨v,_,hv⟩ := approx m
    simpa only [h,zero_mul,zero_sub,dvd_neg] using hv
  · intro h
    apply separated
    intro m
    obtain ⟨v,u,hv⟩ := approx m
    rw [h, sub_zero, u.dvd_mul_right] at hv
    exact hv

private theorem eval_flip (P : W[X]) (t : W) : (flip P).eval t = P.eval (-t) := by
  rw [flip_apply,eval_comp,eval_neg,eval_X]

/-- At a pair of opposite parameters both components vanish. The argument
includes the coincident pair at zero and uses only the residue of S. -/
theorem Exact.vanish (e : Exact G D P Q) (sh : Shape n P Q) {t : W}
    (hp : D.eval t = 0) (hm : D.eval (-t) = 0) : P.eval t = 0 ∧ Q.eval t = 0 := by
  have hP : P.eval (-t) = (-1)^n * P.eval t := by
    rw [← eval_flip, sh.1.flip_eq, eval_mul, eval_pow, eval_neg, eval_one, Nat.add_zero]
  have hQ : Q.eval (-t) = -((-1)^n * Q.eval t) := by
    rw [← eval_flip, sh.2.flip_eq, eval_mul, eval_pow, eval_neg, eval_one, pow_add,
      show (-1:W)^7 = -1 from (by decide : Odd 7).neg_one_pow]
    ring
  have q : Q.eval t = 0 := by
    apply separated
    intro m
    obtain ⟨s,v,hs,_,eq⟩ := e m
    have h₁ := eval_error hp eq
    have h₂ := eval_error hm eq
    rw [hP,hQ,show (-1:W)^n * P.eval t + s.eval (-t) * -((-1)^n * Q.eval t) =
      (-1)^n * (P.eval t - s.eval (-t)*Q.eval t) by ring,
      (isUnit_one.neg.pow n).dvd_mul_left] at h₂
    have unit := unit_sum (eval_residue hs.unit t) (eval_residue hs.unit (-t))
    apply unit.dvd_mul_left.mp
    rw [show (s.eval t + s.eval (-t))*Q.eval t =
      (P.eval t + s.eval t*Q.eval t) - (P.eval t - s.eval (-t)*Q.eval t) by ring]
    exact dvd_sub h₁ h₂
  refine ⟨separated fun m => ?_,q⟩
  obtain ⟨_,_,_,_,eq⟩ := e m
  simpa only [q,mul_zero,add_zero] using eval_error hp eq

theorem Exact.cancel (e : Exact G (L*D) (L*P) (L*Q)) (hm : L.Monic) :
    Exact G D P Q := by
  intro m
  obtain ⟨S,V,s,v,h⟩ := e m
  refine ⟨S,V,s,v,seven_prime.pow_dvd_of_dvd_mul_left (a := L) _ ?_ ?_⟩
  · intro hL
    exact red_monic hm ((poly_seven_dvd_iff _).mp hL)
  · rw [show L * (D*V - (P+S*Q)) = L*D*V - (L*P+S*(L*Q)) by ring]
    exact h

theorem frob_quotient (hm : L.Monic) (hl : frob L = L) (hp : frob P = P)
    (he : P = L*Q) : frob Q = Q := by
  rw [he,map_mul,hl] at hp
  exact mul_left_cancel₀ hm.ne_zero hp

private theorem Fits.cancel_X (h : Fits (n+1) a (X*P)) : Fits n a P := by
  intro i hi
  have := h (i+1) (by rw [coeff_X_mul]; exact hi)
  omega

/-- Remove a zero parameter, representing a copy of the point at infinity. -/
theorem Exact.cancel_zero (e : Exact G (X*D) P Q) (sh : Shape (n+1) P Q) :
    ∃ P' Q' : W[X], P = X*P' ∧ Q = X*Q' ∧ Exact G D P' Q' ∧ Shape n P' Q' := by
  obtain ⟨p,q⟩ := e.vanish sh (t := 0) (by simp) (by simp)
  have dvd {F : W[X]} (h : F.eval 0 = 0) : X ∣ F := by
    simpa using (dvd_iff_isRoot.mpr (show F.IsRoot 0 from h))
  obtain ⟨P',rfl⟩ := dvd p
  obtain ⟨Q',rfl⟩ := dvd q
  exact ⟨P',Q',rfl,rfl,e.cancel monic_X,sh.1.cancel_X,sh.2.cancel_X⟩

private theorem pair_dvd {t : W} (ht : t ≠ 0) (hp : P.eval t = 0) (hm : P.eval (-t) = 0) :
    X^2-C (t^2) ∣ P := by
  obtain ⟨p,ep⟩ := dvd_iff_isRoot.mpr (show P.IsRoot t from hp)
  rw [ep,eval_mul,eval_sub,eval_X,eval_C] at hm
  have h : -t - t ≠ 0 := sub_ne_zero.mpr (fun e => ht (CharZero.neg_eq_self_iff.mp e))
  have r : X - C (-t) ∣ p := dvd_iff_isRoot.mpr ((mul_eq_zero.mp hm).resolve_left h)
  rw [map_pow, sq_sub_sq, mul_comm (X+C t), ep]
  rw [map_neg,sub_neg_eq_add] at r
  exact mul_dvd_mul_left _ r

private theorem Fits.cancel_pair {c : W} (h : Fits (n+2) a ((X^2-C c)*P)) :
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
theorem Exact.cancel_pair {t : W} (e : Exact G ((X-C t)*(X+C t)*D) P Q)
    (sh : Shape (n+2) P Q) (ht : t ≠ 0) :
    ∃ P' Q' : W[X], P = (X^2-C (t^2))*P' ∧ Q = (X^2-C (t^2))*Q' ∧
      Exact G D P' Q' ∧ Shape n P' Q' := by
  obtain ⟨p,q⟩ := e.vanish sh (t := t) (by simp) (by simp)
  obtain ⟨p',q'⟩ := e.vanish sh (t := -t) (by simp) (by simp)
  obtain ⟨P',rfl⟩ := pair_dvd ht p p'
  obtain ⟨Q',rfl⟩ := pair_dvd ht q q'
  rw [show (X-C t)*(X+C t) = X^2-C (t^2) by rw [map_pow]; ring] at e
  exact ⟨P',Q',rfl,rfl,e.cancel (monic_X_pow_sub_C _ (by decide)),sh.1.cancel_pair,
    sh.2.cancel_pair⟩

#print axioms Exact.norm
#print axioms Exact.eval_iff
#print axioms Exact.cancel_zero
#print axioms Exact.cancel_pair

end
end Proofs.Beal.FortyOneCusp
