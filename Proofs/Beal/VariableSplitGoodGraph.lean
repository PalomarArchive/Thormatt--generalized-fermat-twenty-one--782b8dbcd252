module

public import Proofs.Beal.VariableGoodPrime
public import Proofs.Beal.VariableSplitCoverAction
import Mathlib.Tactic

/-! # Good-prime orders with rational branches

The reduced graph may contain x = 0. At either branch the normalized
signed ratio has valuation equal to that of (2β)² or its reciprocal.
These two cases allow the usual two-factor argument on every graph.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitGoodGraph
open Polynomial VariableCover VariableMumford VariableGraph VariableSplitSymbol
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 850000
variable {k : Type*} [Field k] {d : k} {N : ℕ}

/-- The reduction argument of VariableMumford.representative, allowing
the abscissa polynomial to vanish at zero. -/
theorem reduced [Fact (Odd N)] [IsDedekindDomain (Cover N d)]
    (P : ClassGroup (Cover N d)) :
    ∃ u v : k[X], u.Monic ∧ u.natDegree ≤ N / 2 ∧ v.degree < u.degree ∧
      u ∣ branchPolynomial N (-d) - v^2 ∧ P = ClassGroup.mk0 (graphIdeal N d u v) := by
  let : IsDomain (Curve N d) := (curveEquiv N d).symm.injective.isDomain _
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective P
  let J := I.val.map (curveEquiv N d)
  have nj : J ≠ ⊥ := (Ideal.map_eq_bot_iff_of_injective (curveEquiv N d).injective).not.mpr
    (nonZeroDivisors.coe_ne_zero I)
  have back : J.map (fromCurve N d) = I.val := by
    change (I.val.map (curveEquiv N d)).map (curveEquiv N d).symm = _
    rw [Ideal.map_symm]
    ext z
    exact Ideal.apply_mem_of_equiv_iff
  obtain ⟨h,u,v,nh,hu,hv,hd,eq⟩ := exists_mumford_form J nj
  obtain ⟨p,q,hp,dp,dq,hpq,α,β,na,nb,rel⟩ := mumford_normal_form u v hu hd hv
  refine ⟨p,q,hp,dp,dq,?_,?_⟩
  · rw [← neg_sub]
    exact dvd_neg.mpr hpq
  · let t := algebraMap k[X] (Curve N d) h
    have nt : t ≠ 0 := algebraMap_ne_zero nh
    have comp : Ideal.span {α} * J = Ideal.span {t*β} * mumfordIdeal N (-d) p q := by
      change J = Ideal.span {t} * mumfordIdeal N (-d) u v at eq
      rw [eq, ← Ideal.span_singleton_mul_span_singleton, mul_left_comm, mul_comm (Ideal.span {α}),
        rel]
      ac_rfl
    have nonzero (z : Curve N d) (nz : z ≠ 0) : fromCurve N d z ≠ 0 :=
      fun hz => nz ((curveEquiv N d).symm.injective (hz.trans (map_zero _).symm))
    apply ClassGroup.mk0_eq_mk0_iff.mpr
    refine ⟨fromCurve N d α, fromCurve N d (t*β), nonzero _ na, nonzero _ (mul_ne_zero nt nb), ?_⟩
    have mapped := congrArg (Ideal.map (fromCurve N d)) comp
    rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, Set.image_singleton, back] at mapped
    exact mapped

variable [NeZero N] [CharZero k] {β : k} (ne : β ≠ 0)
  {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (V : Valuation k Γ)
  (good : ∃ γ, V (2*β)=γ^N)

omit [NeZero N] in
include good in
theorem first (p : k[X]⁰) (h : (p:k[X])=X-C β) :
    ∃ γ, V (ratio ne p : k)=γ^N := by
  obtain ⟨γ,hγ⟩ := good
  refine ⟨(γ^2)⁻¹,?_⟩
  rw [linear_branch ne p h,Valuation.map_neg,map_inv₀,map_pow,hγ,pow_right_comm,inv_pow]

include good in
theorem linear_factor {a b : k} (h : a^N=b^2-β^2)
    (p : k[X]⁰) (e : (p:k[X])=X-C b) : ∃ γ, V (ratio ne p : k)=γ^N := by
  by_cases hp : b=β
  · exact first ne V good p (by rw [e,hp])
  by_cases hm : b= -β
  · have g : ∃ γ, V (2*(-β))=γ^N := by simpa [mul_neg] using good
    obtain ⟨γ,eq⟩ := first (neg_ne_zero.mpr ne) V g p (by rw [e,hm])
    have flip : ratio ne p = (ratio (neg_ne_zero.mpr ne) p)⁻¹ := by
      simp only [ratio,MonoidHom.div_apply,inv_div,neg_neg]
    exact ⟨γ⁻¹,by rw [flip,Units.val_inv_eq_inv_val,map_inv₀,eq,inv_pow]⟩
  have np : β-b ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have nm : -β-b ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
  have na : a ≠ 0 := by
    intro r
    have z := mul_ne_zero np nm
    apply z
    rw [r,zero_pow (NeZero.ne N)] at h
    linear_combination -h
  rw [unramified ne p (by simpa only [e,eval_sub,eval_X,eval_C] using np)
    (by simpa only [e,eval_sub,eval_X,eval_C] using nm),e,eval_sub,eval_X,eval_C,eval_sub,eval_X,eval_C,
    show (β-b)/(-β-b)=(b-β)/(b+β) by
      rw [show β-b= -(b-β) by ring,show -β-b= -(b+β) by ring,neg_div_neg_eq]]
  exact VariableGoodPrime.point_valuation V (by linear_combination -h) na good

include good in
theorem ordinate (s : Multiset k) (f : k[X])
    (points : ∀ a ∈ s, a^N=(f.eval a)^2-β^2)
    (p : k[X]⁰) (e : (p:k[X])=ordinatePoly s f) : ∃ γ, V (ratio ne p : k)=γ^N := by
  induction s using Multiset.induction_on generalizing p with
  | empty =>
    have ep : p=1 := Subtype.ext (by simpa [ordinatePoly] using e)
    exact ⟨1,by rw [ep,map_one,Units.val_one,map_one,one_pow]⟩
  | cons a s ih =>
    let u : k[X]⁰ := ⟨X-C (f.eval a),mem_nonZeroDivisors_of_ne_zero (X_sub_C_ne_zero _)⟩
    let w : k[X]⁰ := ⟨ordinatePoly s f,mem_nonZeroDivisors_of_ne_zero
      (monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).ne_zero⟩
    have ep : p = u*w := Subtype.ext (by
      change (p:k[X])=(X-C (f.eval a))*ordinatePoly s f
      simpa only [ordinatePoly,Multiset.map_cons,Multiset.prod_cons] using e)
    obtain ⟨u',hu⟩ := linear_factor ne V good (points a (by simp)) u rfl
    obtain ⟨w',hw⟩ := ih (fun b hb => points b (Multiset.mem_cons_of_mem hb)) w rfl
    exact ⟨u'*w',by rw [ep,map_mul,Units.val_mul,map_mul,hu,hw,mul_pow]⟩

#print axioms reduced
#print axioms ordinate
end
end Proofs.Beal.VariableSplitGoodGraph
