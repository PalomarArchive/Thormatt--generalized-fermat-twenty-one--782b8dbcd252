module

public import Proofs.Beal.VariableSplitFactor
public import Proofs.Beal.VariableStable
import all Proofs.Beal.VariableFixed
import Mathlib.Tactic

/-! # A stable representative for a fixed class on the split cover

The two integral multipliers realizing the class relation have proportional
norms. At a chosen rational branch point they therefore have the same order.
Clear both local denominators and cancel that power of x. The ratio of
the remaining branch values gives a constant normalization, so the cyclic
sum from `VariableFixed` works over the base field itself.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFixed

open Polynomial VariableCover VariableCyclic VariableSplitFactor
open scoped nonZeroDivisors
noncomputable section

variable {k : Type*} [Field k] {q : ℕ} [NeZero q] {d β : k}
  (r : k) (hr : IsPrimitiveRoot r q) (hβ : β ^ 2 = d)

local notation "rot" => scaleHom q d r hr.pow_eq_one
local notation "turn" => turnIdeal d r hr
local notation "N" => Algebra.norm k[X] (S := Cover q d)
local notation "ev" => pointEvaluation 0 β (at_branch q hβ)

/-- Rotation fixes evaluation at a rational branch point. -/
theorem ev_turn (z : Cover q d) : ev (rot z) = ev z := by
  have h : (ev).comp (rot).toRingHom = ev := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro p
      change ev (rot (algebraMap k[X] _ p)) = ev (algebraMap k[X] _ p)
      rw [AlgHom.commutes]
    · change ev (rot (x q d)) = ev (x q d)
      rw [scale_x, map_mul, show ev (x q d) = 0 from AdjoinRoot.lift_root .., mul_zero]
  exact DFunLike.congr_fun h z

variable [CharZero k] [IsDedekindDomain (Cover q d)]

section Normalize
variable (ne : β ≠ 0) [Fact (Odd q)]
include hβ ne

/-- Clear both denominators before cancelling the common power. This only
requires the order at the chosen branch, regardless of the opposite branch. -/
private theorem clear_branch (I : Ideal (Cover q d)) (ni : I ≠ ⊥)
    (a b : Cover q d) (na : a ≠ 0) (nb : b ≠ 0)
    (eq : Ideal.span {a} * turn I = Ideal.span {b} * I) :
    ∃ u v : Cover q d, Ideal.span {u} * turn I = Ideal.span {v} * I ∧
      ev u ≠ 0 ∧ ev v ≠ 0 := by
  obtain ⟨c, nc, h⟩ := VariableFixed.norm_ratio d r hr I ni eq
  obtain ⟨u, s, ha, hu, hs⟩ := factor_at_order hβ ne a na
  obtain ⟨v, t, hb, hv, ht⟩ := factor_at_order hβ ne b nb
  rw [h, rootMultiplicity_C_mul nc] at ha
  let w := x q d ^ ((N b).rootMultiplicity β)
  have hw : Ideal.span {w} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (pow_ne_zero _ (x_ne_zero q d))
  have left : w * (u * t) = s * t * a := by
    rw [← mul_assoc, show w * u = a * s from ha.symm]
    ac_rfl
  have right : w * (v * s) = s * t * b := by
    rw [← mul_assoc, show w * v = b * t from hb.symm]
    ac_rfl
  refine ⟨u * t, v * s, ?_, by rw [map_mul]; exact mul_ne_zero hu ht,
    by rw [map_mul]; exact mul_ne_zero hv hs⟩
  apply mul_left_cancel₀ hw
  rw [← mul_assoc, ← mul_assoc, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton, left, right,
    ← Ideal.span_singleton_mul_span_singleton (s * t) a,
    ← Ideal.span_singleton_mul_span_singleton (s * t) b, mul_assoc, mul_assoc, eq]

private theorem normalized (I : Ideal (Cover q d)) (ni : I ≠ ⊥)
    (a b : Cover q d) (na : a ≠ 0) (nb : b ≠ 0)
    (eq : Ideal.span {a} * turn I = Ideal.span {b} * I) :
    ∃ u v : Cover q d, Ideal.span {u} * turn I = Ideal.span {v} * I ∧
      N u = N v ∧ ev u = ev v ∧ ev u ≠ 0 := by
  obtain ⟨u, v, uv, hu, hv⟩ := clear_branch r hr hβ ne I ni a b na nb eq
  obtain ⟨c, _, h⟩ := VariableFixed.norm_ratio d r hr I ni uv
  let t := ev u / ev v
  have ht : t ^ q = c := by
    have e := congrArg (Polynomial.eval β) h
    rw [eval_mul, eval_C, eval_norm hβ, eval_norm hβ] at e
    rw [show t = ev u / ev v from rfl, div_pow, e, mul_div_cancel_right₀ _ (pow_ne_zero _ hv)]
  have unit : IsUnit (constMap q d t) :=
    (isUnit_iff_ne_zero.mpr (div_ne_zero hu hv)).map (constMap q d)
  refine ⟨u, constMap q d t * v, ?_, ?_, ?_, hu⟩
  · rw [Ideal.span_singleton_mul_left_unit unit, uv]
  · have dim : Module.finrank k[X] (Cover q d) = q := (basis q d).finrank.trans (cover_degree q d)
    rw [h, map_mul, constMap, RingHom.comp_apply, Algebra.norm_algebraMap,
      dim, ← map_pow, ht]
  · rw [map_mul, ev_const, show t = ev u / ev v from rfl, div_mul_cancel₀ _ hv]

end Normalize

private theorem cyclic_sum {u v : Cover q d} (h : N u = N v) (e : ev u = ev v)
    (n : ev u ≠ 0) : ∃ m : Cover q d, m ≠ 0 ∧ v * rot m = u * m := by
  let f := (rot).toRingHom
  let m := mixed q f v u
  have orbit_eq : orbit q f v = orbit q f u := by
    change orbit q rot v = orbit q rot u
    rw [← element_orbit d r hr, ← element_orbit d r hr, h]
  have period : f^[q] u = u := by
    change rot^[q] u = u
    rw [← rot_iterate d r hr, rotation_period d r hr]
    rfl
  refine ⟨m, ?_, mixed_identity f v u orbit_eq period⟩
  have same (z : Cover q d) (i : ℕ) : ev (f^[i] z) = ev z := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (ev_turn r hr hβ _).trans ih
  have all (i : ℕ) (z : Cover q d) : ev (orbit i f z) = (ev z)^i := by
    simp only [orbit, map_prod, same, Finset.prod_const, Finset.card_range]
  have value : ev m = q * (ev u)^q := by
    have term (i : ℕ) (hi : i ∈ Finset.range q) :
        ev (mixedTerm q f v u i) = (ev u)^q := by
      rw [mixedTerm, map_mul, all, all, same, ← e, ← pow_add,
        Nat.add_sub_of_le (Finset.mem_range.mp hi).le]
    rw [show m = ∑ i ∈ Finset.range q, mixedTerm q f v u i from rfl, map_sum,
      Finset.sum_congr rfl term, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  intro zero
  have nq : (q : k) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  exact (mul_ne_zero nq (pow_ne_zero _ n)) (by rw [← value, zero, map_zero])

include hβ in
/-- A fixed class has a representative fixed as an integral ideal. -/
theorem stable_representative [Fact (Odd q)] (ne : β ≠ 0) (P : ClassGroup (Cover q d))
    (fixed : rotateClass r hr.pow_eq_one P = P) :
    ∃ I : (Ideal (Cover q d))⁰, ClassGroup.mk0 I = P ∧ turn I.val = I.val := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective P
  rw [rotateClass, ClassGroup.map_mk0 (rotation q d r hr.pow_eq_one).toRingHom
    (rotation q d r hr.pow_eq_one).injective I] at fixed
  obtain ⟨a,b,na,nb,eq⟩ := ClassGroup.mk0_eq_mk0_iff.mp fixed
  obtain ⟨u,v,uv,h,e,n⟩ := normalized r hr hβ ne I.val (nonZeroDivisors.coe_ne_zero I) a b na nb eq
  obtain ⟨m,nm,hm⟩ := cyclic_sum r hr hβ h e n
  let M := ElevenKummerHom.principalIdeal m nm
  have pm : ClassGroup.mk0 M = 1 := (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨m,rfl⟩⟩
  refine ⟨M*I, by rw [map_mul, pm, one_mul], ?_⟩
  have nv : v ≠ 0 := fun h => n (by rw [e, h, map_zero])
  have pv : Ideal.span {v} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr nv
  change turn (Ideal.span {m} * I.val) = Ideal.span {m} * I.val
  apply mul_left_cancel₀ pv
  rw [map_mul, ideal_principal, ← mul_assoc, Ideal.span_singleton_mul_span_singleton,
    hm, ← Ideal.span_singleton_mul_span_singleton, mul_comm (Ideal.span {u}), mul_assoc, uv]
  ac_rfl

#print axioms stable_representative

end
end Proofs.Beal.VariableSplitFixed
