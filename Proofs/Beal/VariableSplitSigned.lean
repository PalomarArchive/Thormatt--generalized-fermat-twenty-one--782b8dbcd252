module

public import Proofs.Beal.VariableSplitSymbol
public import Proofs.Beal.VariableSplitFactor
public import Proofs.Beal.VariableSigned
import Mathlib.Tactic

/-! # Class characters when the two branch ordinates are rational

Leading values on element norms are q-th powers separately at each
branch. Their ratio also cancels the choice of polynomial generator.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSigned
open Polynomial VariableCover VariableSplitSymbol ElevenKummerHom
open scoped nonZeroDivisors
noncomputable section

variable {k : Type*} [Field k] [CharZero k] {q : ℕ} [NeZero q] {d β : k}
  [IsDedekindDomain (Cover q d)] (hβ : β^2=d) (ne : β ≠ 0)

theorem generator_eq (I : (Ideal (Cover q d))⁰) (p : k[X]⁰)
    (eq : Ideal.relNorm k[X] (I:Ideal (Cover q d))=Ideal.span {(p:k[X])}) :
    ratio ne (normGenerator I)=ratio ne p :=
  associated ne (Ideal.span_singleton_eq_span_singleton.mp ((span_generator I).trans eq))

variable [Fact (Odd q)]

include hβ in
theorem side_power (z : Cover q d) (hz : z ≠ 0) : side ne (normPolynomial z hz) ∈ powers q k := by
  let ev := pointEvaluation 0 β (VariableSplitFactor.at_branch q hβ)
  obtain ⟨m,u,v,e,hu,hv⟩ := VariableSplitFactor.factor hβ ne z hz
  have nu : u ≠ 0 := fun h => hu (by rw [h,map_zero])
  have nv : v ≠ 0 := fun h => hv (by rw [h,map_zero])
  have nz : branchPoly d ≠ 0 := by
    intro h
    have hd : (branchPoly d).natDegree=2 := natDegree_X_pow_sub_C _
    rw [h,natDegree_zero] at hd
    contradiction
  let b : k[X]⁰ := ⟨branchPoly d,mem_nonZeroDivisors_of_ne_zero nz⟩
  have eq : normPolynomial z hz * normPolynomial v nv = b^m * normPolynomial u nu := by
    have he := congrArg (Algebra.norm k[X]) e
    rw [map_mul,map_mul,map_pow,norm_x] at he
    exact Subtype.ext he
  have good (w : Cover q d) (nw : w ≠ 0) (hw : ev w ≠ 0) :
      (side ne (normPolynomial w nw):k) = ev w^q := by
    have val : ((normPolynomial w nw):k[X]).eval β = ev w^q := VariableSplitFactor.eval_norm hβ w
    exact (side_eval ne _ (val.symm ▸ pow_ne_zero q hw)).trans val
  have h := congrArg (side ne) eq
  rw [map_mul,map_mul,map_pow,side_branch ne hβ b rfl,one_pow,one_mul] at h
  have hz' : side ne (normPolynomial z hz) =
      side ne (normPolynomial u nu) / side ne (normPolynomial v nv) := by
    rw [← h,div_eq_mul_inv,mul_assoc,mul_inv_cancel,mul_one]
  rw [hz']
  refine ⟨(Units.mk0 (ev u) hu / Units.mk0 (ev v) hv), Units.ext ?_⟩
  change (((Units.mk0 (ev u) hu / Units.mk0 (ev v) hv)^q:kˣ):k)=_
  rw [Units.val_pow_eq_pow_val,Units.val_div_eq_div_val,Units.val_div_eq_div_val,
    good _ _ hu,good _ _ hv,div_pow]
  rfl

include hβ in
theorem principal_power (z : Cover q d) (hz : z ≠ 0) :
    ratio ne (normPolynomial z hz) ∈ powers q k :=
  (powers q k).div_mem (side_power hβ ne z hz)
    (side_power ((neg_sq β).trans hβ) (neg_ne_zero.mpr ne) z hz)

variable (q)

def idealCharacter : (Ideal (Cover q d))⁰ →* kˣ where
  toFun I := ratio ne (normGenerator I)
  map_one' := by
    exact (generator_eq ne 1 1 (by simp)).trans (map_one _)
  map_mul' I J := by
    apply (generator_eq ne (I*J) (normGenerator I*normGenerator J) ?_).trans (map_mul _ _ _)
    change Ideal.relNorm k[X] ((I:Ideal (Cover q d))*(J:Ideal (Cover q d)))=_
    rw [map_mul,←span_generator,←span_generator,Ideal.span_singleton_mul_span_singleton]
    rfl



/-- The signed branch ratio descends through principal ideals. -/
def signedCharacter : ClassGroup (Cover q d) →* PowerClasses q k :=
  descendIdealHom ((QuotientGroup.mk' (powers q k)).comp (idealCharacter (d:=d) q ne)) (by
    intro z hz
    apply (QuotientGroup.eq_one_iff _).mpr
    change ratio ne (normGenerator (principalIdeal z hz))∈powers q k
    rw [generator_eq ne _ (normPolynomial z hz) (by
      change Ideal.relNorm k[X] (Ideal.span {z})=Ideal.span {Algebra.norm k[X] z}
      rw [Ideal.relNorm_singleton,Algebra.intNorm_eq_norm])]
    exact principal_power hβ ne z hz)

/-- Raising the signed ratio to the inverse of two modulo q recovers
the ordinary branch evaluation. -/
def curveCharacter : ClassGroup (Cover q d) →* PowerClasses q k :=
  { toFun := fun P => (signedCharacter q hβ ne P)^(q/2+1)
    map_one' := by rw [map_one,one_pow]
    map_mul' := by intro P Q; rw [map_mul]; exact mul_pow (signedCharacter q hβ ne P) (signedCharacter q hβ ne Q) (q/2+1) }

variable {q}

theorem character_mk0 (I : (Ideal (Cover q d))⁰) :
    curveCharacter q hβ ne (ClassGroup.mk0 I)=
      ((QuotientGroup.mk' (powers q k)) (ratio ne (normGenerator I)))^(q/2+1) := by
  change (signedCharacter q hβ ne (ClassGroup.mk0 I))^(q/2+1)=_
  rw [signedCharacter,descendIdealHom_mk0]
  rfl

theorem character_rotate (z : k) (hz : z^q=1) (P : ClassGroup (Cover q d)) :
    curveCharacter q hβ ne (rotateClass z hz P)=curveCharacter q hβ ne P := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  let e := rotation q d z hz
  change curveCharacter q hβ ne (ClassGroup.map e.toRingHom e.injective (ClassGroup.mk0 I))=_
  rw [ClassGroup.map_mk0 e.toRingHom e.injective I,character_mk0,character_mk0]
  congr 3
  apply Subtype.ext
  change Submodule.IsPrincipal.generator (Ideal.relNorm k[X] ((I:Ideal (Cover q d)).map (rotation q d z hz)))=_
  rw [Ideal.relNorm_map_algEquiv]
  rfl

/-- The ordinary character kills every image of the isogeny one minus rotation. -/
theorem character_isogeny (z : k) (hz : z^q=1) (P : ClassGroup (Cover q d)) :
    curveCharacter q hβ ne (P / rotateClass z hz P)=1 := by
  rw [_root_.map_div,character_rotate]
  exact div_self' (curveCharacter q hβ ne P)


/-- The ordinary formula applies away from the two branch points. -/
theorem signed_point (a b : k) (hc : a^q=b^2-d) (a0 : a≠0) :
    ∃ t : kˣ, (t:k)=(b-β)/(b+β) ∧
      signedCharacter q hβ ne (pointIdealClass a b hc)=QuotientGroup.mk' (powers q k) t := by
  let aux : k[X]⁰ := ⟨X-C b,mem_nonZeroDivisors_of_ne_zero (X_sub_C_ne_zero _)⟩
  have product : (b-β)*(b+β)=a^q := by rw [mul_comm,←sq_sub_sq,hβ,hc]
  have pos := mul_ne_zero_iff.mp (product ▸ pow_ne_zero q a0)
  refine ⟨ratio ne aux,?_,?_⟩
  · have ev (t : k) : (aux:k[X]).eval t = -(b-t) := by
      change (X-C b).eval t = _
      rw [eval_sub,eval_X,eval_C]; ring
    rw [unramified ne aux (by rw [ev]; exact neg_ne_zero.mpr pos.1)
      (by rw [ev,sub_neg_eq_add]; exact neg_ne_zero.mpr pos.2),ev,ev,sub_neg_eq_add,neg_div_neg_eq]
  · rw [pointIdealClass,signedCharacter,descendIdealHom_mk0]
    exact congrArg (QuotientGroup.mk' (powers q k))
      (generator_eq ne (pointElement a b hc) aux (pointNorm a b hc))

theorem ordinary_point (a b : k) (hc : a^q=b^2-d) (a0 : a≠0) :
    ∃ u : kˣ, (u:k)=b-β ∧
      curveCharacter q hβ ne (pointIdealClass a b hc)=QuotientGroup.mk' (powers q k) u := by
  obtain ⟨t,ht,he⟩ := signed_point hβ ne a b hc a0
  have product : (b-β)*(b+β)=a^q := by rw [mul_comm,←sq_sub_sq,hβ,hc]
  have pos := (mul_ne_zero_iff.mp (product ▸ pow_ne_zero q a0))
  let u := Units.mk0 _ pos.1
  let r := Units.mk0 a a0
  change (t:k)=(b-β)/(b+β) at ht
  have eq : t^(q/2+1)=u*(u/r^(q/2+1))^q := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val,Units.val_mul,Units.val_div_eq_div_val,Units.val_mk0,u,r]
    have ev : (t:k)=(b-β)^2/(a)^q := by
      rw [ht,←product]
      field_simp [pos.1,pos.2]
    have hdeg : 2*(q/2+1) = q+1 := by
      obtain ⟨m,hm⟩ := (Fact.out : Odd q)
      omega
    rw [ev, div_pow, ← pow_mul, hdeg, pow_succ', div_pow, ← pow_mul,
      ← pow_mul, Nat.mul_comm (q/2+1) q, mul_div_assoc]
  refine ⟨u,rfl,?_⟩
  change (signedCharacter q hβ ne (pointIdealClass a b hc))^(q/2+1)=_
  rw [he,←map_pow,eq,map_mul]
  have zero : QuotientGroup.mk' (powers q k) ((u/r^(q/2+1))^q)=1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩
  rw [zero]; exact mul_one (QuotientGroup.mk' (powers q k) u)


#print axioms principal_power
#print axioms character_isogeny
#print axioms signed_point
#print axioms ordinary_point

end
end Proofs.Beal.VariableSplitSigned
