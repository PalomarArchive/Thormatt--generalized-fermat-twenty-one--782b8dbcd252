module

public import Proofs.Beal.FortyOneParameters
import Mathlib.Tactic

/-! # From the cusp norm to a principal point divisor

Reverse the admissible polynomials in the coordinates X−x₀ = t⁻²,
Y = S(t)t⁻⁷. The split norm in t gives a split norm in X, tested at
the infinitely many positive integer parameters. Nonvanishing of the
opposite sign selects each point with its full multiplicity.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneCusp

open Polynomial
open FortyOneWitt (W)
open FortyOneWittPoints (origin S beta)
open FortyOneIntegral (Ambient)
open FortyOneBases (localBase mem_localBase)
open FortyOneFields (integerFrob)
open FortyOneCharacter (Branch)
open FortyOneLocalPower (incl)
open FortyOneDiskClass (disk incl_injective incl_fixed)
open FortyOneCurves (localD)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

private abbrev into := localBase.subtype

private def fixedScalar (v : W) (hv : integerFrob v = v) : localBase :=
  ⟨incl v, mem_localBase.mpr (incl_fixed v hv)⟩

private theorem into_fixed (v : W) (hv : integerFrob v = v) :
    into (fixedScalar v hv) = incl v := rfl

private abbrev pointX (b : Branch) (t : Param) :=
  FortyOneDiskClass.X b t.val t.property

private abbrev pointY (b : Branch) (t : Param) :=
  FortyOneDiskClass.Y b t.val t.property

private theorem pointX_val (b : Branch) (t : Param) :
    into (pointX b t) = incl (origin b) + 1/(incl t.val)^2 := rfl

private theorem pointY_val (b : Branch) (t : Param) :
    into (pointY b t) = incl (S b t.val)/(incl t.val)^7 := rfl

private theorem incl_nz {t : W} (h : t ≠ 0) : incl t ≠ 0 :=
  (map_ne_zero_iff incl incl_injective).mpr h

private theorem center_ne (m : ℕ) : (center (m+1)).val ≠ 0 := by
  change ((m+1:ℕ):W) ≠ 0
  exact_mod_cast m.succ_ne_zero

private theorem many_points (b : Branch) (F G : localBase[X])
    (he : ∀ t : Param, t.val ≠ 0 → F.eval (pointX b t) = G.eval (pointX b t)) : F = G := by
  let f (m : ℕ) := pointX b (center (m+1))
  have inj : Function.Injective f := by
    intro i j eq
    have e := congrArg into eq
    dsimp only [f] at e
    rw [pointX_val, pointX_val, add_right_inj, one_div, one_div, inv_inj, ← map_pow,
      ← map_pow] at e
    have h : ((i+1:ℕ):W)^2 = ((j+1:ℕ):W)^2 := incl_injective e
    have hn : (i+1)^2 = (j+1)^2 := by exact_mod_cast h
    nlinarith
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨m,rfl⟩
  exact he _ (center_ne m)

private theorem coeff_fixed {P : W[X]} (fp : frob P = P) (i : ℕ) :
    integerFrob (P.coeff i) = P.coeff i := by
  change P.map integerFrob = P at fp
  rw [← coeff_map, fp]

/-- Reversal, with offset seven for the coefficient of the ordinate.
The formulation avoids negative powers when the order is below seven. -/
private theorem reverse_exists (b : Branch) {n a : ℕ} {P : W[X]} (fit : Fits n a P)
    (fp : frob P = P) :
    ∃ A : localBase[X], ∀ t : Param, t.val ≠ 0 →
      incl t.val ^ n * into (A.eval (pointX b t)) = incl t.val ^ a * incl (P.eval t.val) := by
  let x₀ := fixedScalar (origin b) (FortyOneWittPoints.origin_fixed b)
  let c (i : ℕ) := fixedScalar (P.coeff i) (coeff_fixed fp i)
  refine ⟨∑ i ∈ P.support, C (c i) * (X-C x₀)^((n-(i+a))/2), ?_⟩
  intro t ht
  have h := incl_nz ht
  rw [eval_finsetSum, map_sum, Finset.mul_sum, eval_eq_sum, Polynomial.sum,
    map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have := fit i (mem_support_iff.mp hi)
  let e := (n-(i+a))/2
  have pe : incl t.val ^ n = incl t.val ^ (i+a) * ((incl t.val)^2)^e := by
    rw [← pow_mul,←pow_add,show i+a+2*e=n by unfold e; omega]
  rw [eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C,
    map_mul,map_pow,map_sub,pointX_val,show into x₀ = incl (origin b) from rfl,
    add_sub_cancel_left,show into (c i) = incl (P.coeff i) from rfl,
    map_mul,map_pow,pe,div_pow,one_pow,pow_add]
  change _ * ((incl t.val)^2)^e * (incl (P.coeff i) * (1 / ((incl t.val)^2)^e)) = _
  field_simp

private theorem fixed_unit (b : Branch) (s : Multiset Param) {P Q : W[X]}
    (fp : frob P = P) (fq : frob Q = Q) {u : W}
    (fac : P^2-poly b*Q^2 = C u * factors s * (factors s).comp (-X)) :
    integerFrob u = u := by
  have neg : frob ((factors s).comp (-X)) = (factors s).comp (-X) := by
    change ((factors s).comp (-X)).map integerFrob = _
    rw [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    rw [show (factors s).map integerFrob = factors s from factors_fixed s]
  have nz : (factors s).comp (-X) ≠ 0 := by
    intro z
    have h := congrArg (fun p : W[X] => p.comp (-X)) z
    simp only [comp_assoc,neg_comp,X_comp,neg_neg,comp_X,zero_comp] at h
    exact (factors_monic s).ne_zero h
  have he := congrArg frob fac
  rw [map_sub,map_pow,map_mul,poly_fixed,map_pow,fp,fq,map_mul,map_mul,frob_C,
    factors_fixed,neg,fac] at he
  exact C_injective (mul_right_cancel₀ (factors_monic s).ne_zero
    (mul_right_cancel₀ nz he.symm))

private def xFactors (b : Branch) (s : Multiset Param) : localBase[X] :=
  (s.map fun v => X - C (pointX b v)).prod

private def squares (s : Multiset Param) : localBase :=
  (s.map fun v => fixedScalar v.val v.property ^ 2).prod

private theorem squares_ne (s : Multiset Param) (nz : ∀ v ∈ s, v.val ≠ 0) :
    squares s ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [squares]
  | cons v s ih =>
    rw [Multiset.forall_mem_cons] at nz
    have h : fixedScalar v.val v.property ≠ 0 := (map_ne_zero into).mp (incl_nz nz.1)
    simpa only [squares, Multiset.map_cons, Multiset.prod_cons] using
      mul_ne_zero (pow_ne_zero 2 h) (ih nz.2)

private theorem pair_eval (b : Branch) (t v : Param) (ht : t.val ≠ 0) (hv : v.val ≠ 0) :
    incl ((t.val-v.val)*(-t.val-v.val)) =
      (incl t.val)^2 * into (fixedScalar v.val v.property ^ 2) *
        into (pointX b t - pointX b v) := by
  have nt := incl_nz ht
  have nv := incl_nz hv
  rw [map_mul, map_sub, map_sub, map_neg, map_pow, into_fixed, map_sub, pointX_val,pointX_val]
  field_simp
  ring

private theorem product_eval (b : Branch) (s : Multiset Param) (nz : ∀ v ∈ s, v.val ≠ 0)
    (t : Param) (ht : t.val ≠ 0) :
    incl ((factors s).eval t.val * (factors s).eval (-t.val)) =
      (incl t.val ^ s.card)^2 * into (squares s) * into ((xFactors b s).eval (pointX b t)) := by
  induction s using Multiset.induction_on with
  | empty => simp [factors,squares,xFactors]
  | cons v s ih =>
    rw [Multiset.forall_mem_cons] at nz
    have xs : xFactors b (v ::ₘ s) = (X-C (pointX b v))*xFactors b s := by simp [xFactors]
    have sqs : squares (v ::ₘ s) = fixedScalar v.val v.property ^ 2 * squares s := by
      simp [squares]
    rw [factors_cons,eval_mul,eval_mul,eval_sub,eval_sub,eval_X,eval_X,eval_C,eval_C,
      mul_mul_mul_comm, map_mul, pair_eval b t v ht nz.1,ih nz.2,xs,sqs,
      Multiset.card_cons,pow_succ,eval_mul,eval_sub,eval_X,eval_C,map_mul into,map_mul into]
    ring

private theorem poly_eval (b : Branch) (t : Param) (ht : t.val ≠ 0) :
    incl ((poly b).eval t.val) = (into (pointX b t)^7 + into (localD b)) * (incl t.val ^ 7)^2 := by
  have nt := incl_nz ht
  simp only [poly, eval_add, eval_pow, eval_one, eval_mul, eval_C, eval_X, map_add,
    map_pow, map_one, map_mul, pointX_val]
  rw [FortyOneDiskClass.incl_beta_sq]
  change _ + into (localD b) * _ = _
  field_simp
  ring

private theorem transfer (b : Branch) (s : Multiset Param) (P Q : W[X])
    (A B : localBase[X])
    (pa : ∀ t : Param, t.val ≠ 0 → incl t.val ^ s.card * into (A.eval (pointX b t)) =
      incl (P.eval t.val))
    (qb : ∀ t : Param, t.val ≠ 0 → incl t.val ^ s.card * into (B.eval (pointX b t)) =
      incl t.val ^ 7 * incl (Q.eval t.val))
    (nz : ∀ v ∈ s, v.val ≠ 0) {u : W} (fu : integerFrob u = u)
    (fac : P^2-poly b*Q^2 = C u * factors s * (factors s).comp (-X)) :
    A^2 - (X^7 + C (localD b))*B^2 = C (fixedScalar u fu * squares s) * xFactors b s := by
  apply many_points b
  intro t ht
  apply into.injective
  apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero s.card (incl_nz ht)))
  have hq := congrArg (fun x : Ambient => x^2) (qb t ht)
  calc
    _ = incl ((P^2-poly b*Q^2).eval t.val) := by
      simp only [eval_sub,eval_pow,eval_mul,eval_add,eval_C,eval_X,
        map_sub,map_mul,map_add,map_pow,poly_eval b t ht, ← pa t ht]
      linear_combination -(into (pointX b t)^7 + into (localD b)) * hq
    _ = _ := by
      rw [fac,eval_mul,eval_mul,eval_C,eval_comp,eval_neg,eval_X,mul_assoc,
        map_mul,product_eval b s nz t ht,eval_mul,eval_C,map_mul into,map_mul into,into_fixed]
      ring

private theorem transfer_free (b : Branch) (t : Param) (ht : t.val ≠ 0)
    {n : ℕ} {P Q : W[X]} {A B : localBase[X]}
    (pa : incl t.val ^ n * into (A.eval (pointX b t)) = incl (P.eval t.val))
    (qb : incl t.val ^ n * into (B.eval (pointX b t)) = incl t.val ^ 7 * incl (Q.eval t.val))
    (free : P.eval t.val - S b t.val * Q.eval t.val ≠ 0) :
    A.eval (pointX b t) - pointY b t * B.eval (pointX b t) ≠ 0 := by
  have nz := pow_ne_zero 7 (incl_nz ht)
  intro eq
  apply incl_nz free
  have h := congrArg into (sub_eq_zero.mp eq)
  rw [map_mul, pointY_val] at h
  rw [map_sub, map_mul, ← pa, h, mul_left_comm, qb, ← mul_assoc, div_mul_cancel₀ _ nz, sub_self]

/-- Once parameters at infinity and cancelling pairs have been removed,
the split cusp norm gives an actual principal divisor over the local
fixed field, with no restriction on repetitions of the remaining points. -/
theorem residual_principal (b : Branch) (s : Multiset Param) (P Q : W[X])
    (sh : Shape s.card P Q) (fp : frob P = P) (fq : frob Q = Q)
    (nz : ∀ t ∈ s, t.val ≠ 0)
    (fac : ∃ u : W, IsUnit u ∧ P^2-poly b*Q^2 = C u * factors s * (factors s).comp (-X))
    (free : ∀ t ∈ s, P.eval t.val - S b t.val * Q.eval t.val ≠ 0) : classes b s = 1 := by
  obtain ⟨u,hu,fac⟩ := fac
  have fu := fixed_unit b s fp fq fac
  obtain ⟨A,pa⟩ := reverse_exists b sh.1 fp
  obtain ⟨B,qb⟩ := reverse_exists b sh.2 fq
  simp only [pow_zero, one_mul] at pa
  have norm := transfer b s P Q A B pa qb nz fu fac
  have unit : fixedScalar u fu ≠ 0 := (map_ne_zero into).mp (incl_nz hu.ne_zero)
  let a (t : {t // t ∈ s}) := pointX b t.val
  let c (t : {t // t ∈ s}) := pointY b t.val
  have curve (t : {t // t ∈ s}) : (a t)^7 = (c t)^2 - localD b :=
    FortyOneDiskClass.curve b _ t.val.property (nz _ t.property)
  have nc (t : {t // t ∈ s}) (_ : t ∈ s.attach) : c t ≠ 0 :=
    FortyOneDiskClass.Y_ne_zero b _ t.val.property (nz _ t.property)
  have nonzero (t : {t // t ∈ s}) (_ : t ∈ s.attach) :
      A.eval (a t) - c t * B.eval (a t) ≠ 0 :=
    transfer_free b t.val (nz _ t.property) (pa _ (nz _ t.property)) (qb _ (nz _ t.property))
      (free _ t.property)
  have prod : (s.attach.map fun i => X-C (a i)).prod = xFactors b s :=
    congrArg Multiset.prod (Multiset.attach_map_val' s (fun t => X-C (pointX b t)))
  have principal := FortyOnePrincipal.principal s.attach a c curve nc A B
    (mul_ne_zero unit (squares_ne s nz)) (by rw [prod]; exact norm) nonzero
  rw [classes, ← Multiset.attach_map_val' s (fun t => disk b t.val t.property)]
  refine Eq.trans ?_ principal
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro t _
  exact FortyOneDiskClass.disk_of_ne _ _ _ (nz _ t.property)

#print axioms residual_principal

end
end Proofs.Beal.FortyOneCusp
