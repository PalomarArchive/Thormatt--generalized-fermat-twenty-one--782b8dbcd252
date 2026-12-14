module

public import Proofs.Beal.VariableSplitLeading
import Mathlib.Tactic

/-! # Transport laws for the branch coefficient

Changing constants acts on leading coefficients. Rotation multiplies
one by the corresponding power of the root of unity. The quotient of
the two leading coefficients is unaffected by units of the cover.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitLeadingLaws
open Polynomial VariableCover VariableLocalization VariableSplitFactor
  VariableSplitLeading
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 6000

variable {L : Type*} [Field L] [CharZero L] {q : ℕ} [NeZero q] [Fact (Odd q)]
  {d β : L} [IsDedekindDomain (Cover q d)] (hb : β^2=d) (ne : β ≠ 0)
  (r : L) (hr : IsPrimitiveRoot r q) (τ : L →+* L) (td : τ d=d) (tb : τ β=β)

local notation "R" => Cover q d
local notation "ev" => pointEvaluation 0 β (at_branch q hb)
local notation "T" => coverMap q τ td
local notation "ρ" => rotation q d r (IsPrimitiveRoot.pow_eq_one hr)

variable {z w : Cover q d}

omit [CharZero L] [Fact (Odd q)] [IsDedekindDomain (Cover q d)] in
include tb in
theorem action_ev (z : R) : ev (T z) = τ (ev z) := by
  have p : (ev).comp T = τ.comp ev := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro g
      change ev (T (algebraMap L[X] _ g)) = τ (ev (algebraMap L[X] _ g))
      rw [map_base,pointEvaluation_base,pointEvaluation_base,←eval_map_apply τ, tb]
    · change ev (T (x q d)) = τ (ev (x q d))
      rw [map_x,show ev (x q d) = 0 from AdjoinRoot.lift_root ..,map_zero]
  exact DFunLike.congr_fun p z

include tb in
theorem action (nz : z ≠ 0) : lead hb ne (T z) = τ (lead hb ne z) := by
  obtain ⟨u,v,f,a,b,c⟩ := spec hb ne nz
  have ord : order β (T z) = order β z := by
    rw [order,order,norm_commutes,eq_rootMultiplicity_map (p:=Algebra.norm L[X] z) τ.injective β,tb]
  apply unique hb ne ((map_ne_zero_iff T (coverMap_injective q τ td)).mpr nz)
  refine ⟨T u,T v,?_,?_,?_,?_⟩
  · rw [←map_mul,f,map_mul,map_pow,map_x,ord]
  · rw [action_ev hb τ td tb]
    exact (map_ne_zero τ).mpr a
  · rw [action_ev hb τ td tb]
    exact (map_ne_zero τ).mpr b
  · rw [action_ev hb τ td tb,action_ev hb τ td tb,c,map_div₀]

theorem rotate (nz : z ≠ 0) : lead hb ne (ρ z) = r^order β z * lead hb ne z := by
  obtain ⟨u,v,f,a,b,c⟩ := spec hb ne nz
  have ord : order β (ρ z) = order β z := by
    unfold order
    exact congrArg (rootMultiplicity β) (Algebra.norm_eq_of_algEquiv (rotation q d r hr.pow_eq_one) z)
  have fixed (y : R) : ev (ρ y) = ev y := VariableSplitFixed.ev_turn r hr hb _
  apply unique hb ne ((map_ne_zero_iff ρ (rotation q d r hr.pow_eq_one).injective).mpr nz)
  refine ⟨constMap q d (r^order β z) * ρ u,ρ v,?_,?_,?_,?_⟩
  · rw [←map_mul,f,map_mul,map_pow,ord,show ρ (x q d) = constMap q d r * x q d from
      scale_x q d r hr.pow_eq_one,mul_pow,←map_pow,mul_comm _ (x q d ^ _),mul_assoc]
  · rw [map_mul,ev_const,fixed]
    exact mul_ne_zero (pow_ne_zero _ (hr.ne_zero (NeZero.ne q))) a
  · rwa [fixed]
  · rw [map_mul,ev_const,fixed,fixed,c,mul_div_assoc]

omit [CharZero L] [IsDedekindDomain (Cover q d)] in
private theorem real_unit (u : Curve q d) (hu : IsUnit u) : u.im = 0 := by
  have h := natDegree_eq_zero_of_isUnit (hu.map QuadraticAlgebra.norm)
  have b : branchPolynomial q (-d) ≠ 0 := by
    intro e
    have hd : (branchPolynomial q (-d)).natDegree=q := natDegree_X_pow_sub_C _
    rw [e,natDegree_zero] at hd
    exact (NeZero.ne q) hd.symm
  rw [QuadraticAlgebra.norm_def,zero_mul,zero_mul,add_zero,←sq,mul_assoc,←sq] at h
  by_contra n
  have eq : (branchPolynomial q (-d) * u.im^2).natDegree = q + 2*u.im.natDegree := by
    exact (natDegree_mul b (pow_ne_zero 2 n)).trans (congrArg₂ (·+·) (natDegree_X_pow_sub_C _) (natDegree_pow u.im 2))
  obtain ⟨i,hi⟩ := (Fact.out : Odd q)
  have d' := natDegree_pow u.re 2
  rcases lt_or_ge (2*u.re.natDegree) (q+2*u.im.natDegree) with a | a
  · rw [natDegree_sub_eq_right_of_natDegree_lt (by omega)] at h
    omega
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)] at h
    omega

theorem unit_equal (u : Rˣ) :
    lead hb ne (u:R) = lead ((neg_sq β).trans hb) (neg_ne_zero.mpr ne) (u:R) := by
  rw [ordinary hb ne ((u.isUnit.map ev).ne_zero),
    ordinary ((neg_sq β).trans hb) (neg_ne_zero.mpr ne)
      ((u.isUnit.map (pointEvaluation 0 (-β) (at_branch q ((neg_sq β).trans hb)))).ne_zero)]
  let a := curveEquiv q d (u:R)
  have e : (u:R) = atX q d a.re := by
    have hy : a.im=0 := real_unit a (u.isUnit.map (curveEquiv q d))
    have z' : fromCurve q d a = (u:R) := (curveEquiv q d).symm_apply_apply _
    rw [fromCurve] at z'
    change atX q d a.re + atX q d a.im * y q d = _ at z'
    rw [hy,map_zero,zero_mul,add_zero] at z'
    exact z'.symm
  rw [e,eval_atX,eval_atX]

def ratio (z : R) := lead hb ne z / lead ((neg_sq β).trans hb) (neg_ne_zero.mpr ne) z

theorem ratio_ne (nz : z≠0) : ratio hb ne z ≠ 0 := div_ne_zero
  (lead_ne hb ne nz) (lead_ne ((neg_sq β).trans hb) (neg_ne_zero.mpr ne) nz)

theorem ratio_mul (nz : z ≠ 0) (nw : w ≠ 0) :
    ratio hb ne (z*w) = ratio hb ne z * ratio hb ne w := by
  rw [ratio,ratio,ratio,lead_mul _ _ nz nw,lead_mul _ _ nz nw,div_mul_div_comm]

theorem ratio_associated (nz : z ≠ 0) (a : Associated z w) :
    ratio hb ne z = ratio hb ne w := by
  obtain ⟨u,rfl⟩ := a
  have h : ratio hb ne (u:R) = 1 := by
    rw [ratio,←unit_equal hb ne,div_self (lead_ne hb ne u.ne_zero)]
  rw [ratio_mul hb ne nz u.ne_zero,h,mul_one]

include tb in
theorem ratio_action (nz : z ≠ 0) : ratio hb ne (T z) = τ (ratio hb ne z) := by
  rw [ratio,ratio,action hb ne τ td tb nz,
    action _ _ τ td (by rw [map_neg,tb]) nz,map_div₀]

#print axioms ratio_associated
#print axioms ratio_action
#print axioms rotate
end
end Proofs.Beal.VariableSplitLeadingLaws
