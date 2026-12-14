module

public import Proofs.Beal.FortyOneCyclic
import Mathlib.Tactic

/-! # Base extension on the cyclic cover of degree seven

A field embedding preserving the parameter induces a map on the affine
coordinate ring and its ideal class group. Relative norms commute with
this map for every ideal. The induced map respects the signed character,
rotation of the abscissa and the classes of affine points.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneLocalization

open Polynomial FortyOneCover FortyOneCyclic
open scoped nonZeroDivisors
noncomputable section
variable {k l : Type*} [Field k] [Field l] (i : k →+* l) {d : k} {e : l} (h : i d=e)

def coverMap : Cover d →+* Cover e :=
  AdjoinRoot.map (mapRingHom i) _ _ (by simp [coverPoly,branchPoly,h])

theorem map_x : coverMap i h (x d)=x e := AdjoinRoot.map_root ..
theorem map_base (p : k[X]) :
    coverMap i h (algebraMap k[X] _ p)=algebraMap l[X] _ (p.map i) := AdjoinRoot.map_of ..

theorem map_y : coverMap i h (y d) = y e := by
  rw [y, map_base, map_X]
  rfl

theorem map_const (v : k) : coverMap i h (constMap d v) = constMap e (i v) := by
  change coverMap i h (algebraMap k[X] _ (C v)) = _
  rw [map_base, map_C]
  rfl

theorem map_atX (p : k[X]) : coverMap i h (atX d p)=atX e (p.map i) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,Polynomial.map_add,hf,hg]
  | monomial n c =>
    rw [←C_mul_X_pow_eq_monomial]
    simp only [map_mul,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,map_pow]
    rw [show atX d (C c)=algebraMap k[X] _ (C c) from eval₂_C ..,
      show atX d X=x d from eval₂_X ..,map_base,map_C,map_x,
      show atX e (C (i c))=algebraMap l[X] _ (C (i c)) from eval₂_C ..,
      show atX e X=x e from eval₂_X ..]

theorem map_graph_span (u v : k[X]) :
    (Ideal.span {atX d u, y d - atX d v}).map (coverMap i h) =
      Ideal.span {atX e (u.map i), y e - atX e (v.map i)} := by
  rw [Ideal.map_span, Set.image_pair, map_sub, map_atX, map_atX, map_y]

theorem map_basis (j : Fin 7) : coverMap i h (sevenBasis d j)=sevenBasis e j := by
  rw [basis_val,basis_val,map_pow,map_x]

theorem map_repr (z : Cover d) (j : Fin 7) :
    (sevenBasis e).repr (coverMap i h z) j=((sevenBasis d).repr z j).map i := by
  have expand : coverMap i h z=∑ b, (((sevenBasis d).repr z b).map i) • sevenBasis e b := by
    conv_lhs => rw [←(sevenBasis d).sum_repr z]
    simp only [map_sum,Algebra.smul_def,map_mul,map_base,map_basis]
  rw [expand]
  classical
  simp [Module.Basis.repr_self,Finsupp.single_apply]

theorem coverMap_injective : Function.Injective (coverMap i h) := by
  intro z w eq
  apply (sevenBasis d).repr.injective
  apply Finsupp.ext
  intro j
  apply Polynomial.map_injective i i.injective
  rw [←map_repr i h,←map_repr i h,eq]

theorem norm_commutes (z : Cover d) :
    Algebra.norm l[X] (coverMap i h z)=(Algebra.norm k[X] z).map i := by
  rw [Algebra.norm_eq_matrix_det (sevenBasis d),Algebra.norm_eq_matrix_det (sevenBasis e)]
  change _=mapRingHom i _
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro a b
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Algebra.leftMulMatrix_eq_repr_mul]
  change (sevenBasis e).repr (coverMap i h z * sevenBasis e b) a=
    ((sevenBasis d).repr (z*sevenBasis d b) a).map i
  rw [←map_basis i h,←map_mul,map_repr]

variable [IsDedekindDomain (Cover d)] [IsDedekindDomain (Cover e)]
local instance freeSource : Module.Free k[X] (Cover d) := Module.Free.of_basis (sevenBasis d)
local instance finiteSource : Module.Finite k[X] (Cover d) := (basis d).finite
local instance freeTarget : Module.Free l[X] (Cover e) := Module.Free.of_basis (sevenBasis e)
local instance finiteTarget : Module.Finite l[X] (Cover e) := (basis e).finite

theorem map_norm_le (I : Ideal (Cover d)) :
    (Ideal.relNorm k[X] I).map (mapRingHom i) ≤ Ideal.relNorm l[X] (I.map (coverMap i h)) := by
  rw [Ideal.map_relNorm,Ideal.relNorm_apply]
  apply Ideal.span_mono
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨coverMap i h z,Ideal.mem_map_of_mem _ hz,?_⟩
  simp only [Function.comp_apply,Algebra.intNorm_eq_norm,norm_commutes]
  rfl

/-- Multiplicativity and a complementary ideal upgrade the inclusion of norm
ideals to equality. This allows arbitrary ramification and multiplicities. -/
theorem ideal_norm_commutes (I : Ideal (Cover d)) :
    (Ideal.relNorm k[X] I).map (mapRingHom i) = Ideal.relNorm l[X] (I.map (coverMap i h)) := by
  by_cases iz : I=⊥
  · simp [iz]
  obtain ⟨a,ha,an⟩ := Submodule.exists_mem_ne_zero_of_ne_bot iz
  have divides : I ∣ Ideal.span {a} := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr ha)
  obtain ⟨J,hJ⟩ := divides
  have jn : J≠⊥ := by
    intro hj
    rw [hj,Ideal.mul_bot,Ideal.span_singleton_eq_bot] at hJ
    exact an hJ
  let F (H : Ideal (Cover d)) := (Ideal.relNorm k[X] H).map (mapRingHom i)
  let G (H : Ideal (Cover d)) := Ideal.relNorm l[X] (H.map (coverMap i h))
  have prod : F I*F J=G I*G J := by
    simp only [F,G,←Ideal.map_mul,←map_mul,←hJ,Ideal.map_span,Set.image_singleton,
      Ideal.relNorm_singleton,Algebra.intNorm_eq_norm,norm_commutes]
    rfl
  have fj : F J ≠ ⊥ := by
    exact (Ideal.map_eq_bot_iff_of_injective (Polynomial.map_injective i i.injective)).not.mpr
      ((Ideal.relNorm_eq_bot_iff (R:=k[X])).not.mpr jn)
  apply le_antisymm (map_norm_le i h I)
  change G I ≤ F I
  apply Ideal.dvd_iff_le.mp
  apply (mul_dvd_mul_iff_right fj).mp
  apply Ideal.dvd_iff_le.mpr
  exact (Ideal.mul_mono_right (I:=G I) (map_norm_le i h J)).trans prod.symm.le

def classMap : ClassGroup (Cover d) →* ClassGroup (Cover e) :=
  ClassGroup.map (coverMap i h) (coverMap_injective i h)

def mappedPolynomial (p : k[X]⁰) : l[X]⁰ :=
  ⟨(p:k[X]).map i,mem_nonZeroDivisors_of_ne_zero <| fun hz =>
    nonZeroDivisors.coe_ne_zero p ((Polynomial.map_injective i i.injective)
      (hz.trans (map_zero (mapRingHom i)).symm))⟩

section Characters
variable {T U : Type*} [Field T] [Field U] [Algebra k T] [Algebra l U]
variable (f : T →+* U) (square : f.comp (algebraMap k T)=(algebraMap l U).comp i)
variable [Fact (Irreducible (branchPoly d))] [Fact (Irreducible (branchPoly e))]
variable (B : T) (hB : B^2=algebraMap k T d) (b : U) (hb : b^2=algebraMap l U e) (sign : f B=b)

include square in
theorem eval_map_commutes (v : T) (p : k[X]) :
    evalRoot (f v) (p.map i)=f (evalRoot v p) := by
  change (p.map i).eval₂ (algebraMap l U) (f v)=f (p.eval₂ (algebraMap k T) v)
  rw [eval₂_map,←square,hom_eval₂]

open ElevenBranchSymbol

omit [IsDedekindDomain (Cover d)] in
theorem signed_of_factor (p q : k[X]⁰) (n : ℕ)
    (fac : (p:k[X])=branchPoly d^n*(q:k[X])) (free : ¬branchPoly d∣(q:k[X])) :
    (signedSymbol B hB p:T)=evalRoot B (q:k[X])/evalRoot (-B) (q:k[X]) := by
  rw [←signed_unramified B hB q free]
  apply congrArg Units.val
  have same : symbol (branchPoly d) p=symbol (branchPoly d) q :=
    Units.ext ((symbol_of_factor _ _ fac free).trans (symbol_of_not_dvd _ _ free).symm)
  simp only [signedSymbol,MonoidHom.div_apply,MonoidHom.comp_apply,same]

omit [IsDedekindDomain (Cover d)] [IsDedekindDomain (Cover e)] in
include h square sign in
theorem signed_map (p : k[X]⁰) :
    signedSymbol b hb (mappedPolynomial i p)=
      Units.map f.toMonoidHom (signedSymbol B hB p) := by
  let q : k[X]⁰ := ⟨branchFreePart (branchPoly d) p,
    mem_nonZeroDivisors_of_ne_zero (branchFreePart_ne_zero _ _)⟩
  have free : ¬branchPoly d∣(q:k[X]) := not_dvd_branchFreePart _ _
  have fac : (p:k[X])=branchPoly d^multiplicity (branchPoly d) (p:k[X])*(q:k[X]) :=
    factor_branchFreePart _ _
  have free' : ¬branchPoly e∣(mappedPolynomial i q:l[X]) := by
    intro hd
    have hz := (branch_kernel b hb _).mpr hd
    change evalRoot b ((q:k[X]).map i)=0 at hz
    rw [←sign,eval_map_commutes i f square,map_eq_zero] at hz
    exact free ((branch_kernel B hB _).mp hz)
  have mf := congrArg (mapRingHom i) fac
  change (mappedPolynomial i p:l[X])=_ at mf
  simp only [map_mul,map_pow] at mf
  have bp : mapRingHom i (branchPoly d)=branchPoly e := by simp [branchPoly,h]
  rw [bp] at mf
  apply Units.ext
  rw [Units.coe_map]
  change _=f _
  rw [signed_of_factor b hb _ (mappedPolynomial i q) _ mf free',signed_of_factor B hB _ q _ fac free,
    map_div₀]
  change evalRoot b ((q:k[X]).map i)/evalRoot (-b) ((q:k[X]).map i)=_
  rw [←sign,←map_neg,eval_map_commutes i f square,eval_map_commutes i f square]

def seventhMap {T U : Type*} [Field T] [Field U] (f : T →+* U) : SeventhClasses T →* SeventhClasses U :=
  QuotientGroup.map _ _ (Units.map f.toMonoidHom) (by
    rintro x ⟨w,rfl⟩
    exact ⟨Units.map f.toMonoidHom w,(map_pow _ _ 7).symm⟩)

include square sign in
theorem signed_character_map (P : ClassGroup (Cover d)) :
    signedCharacter b hb (classMap i h P) = seventhMap f (signedCharacter B hB P) := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  rw [classMap, ClassGroup.map_mk0, signedCharacter, signedCharacter,
    ElevenKummerHom.descendIdealHom_mk0, ElevenKummerHom.descendIdealHom_mk0]
  simp only [MonoidHom.comp_apply, idealCharacter, MonoidHom.coe_mk, OneHom.coe_mk]
  let q := mappedPolynomial i (normGenerator I)
  rw [signed_generator_eq b hb _ q (by
    change Ideal.relNorm l[X] ((I:Ideal (Cover d)).map (coverMap i h))=_
    rw [←ideal_norm_commutes i h,←span_generator,Ideal.map_span,Set.image_singleton]
    rfl)]
  exact congrArg (QuotientGroup.mk' _) (signed_map i h f square B hB b hb sign (normGenerator I))

include square sign in
theorem character_map (P : ClassGroup (Cover d)) :
    curveCharacter b hb (classMap i h P)=seventhMap f (curveCharacter B hB P) := by
  change (signedCharacter b hb (classMap i h P))^4 = seventhMap f ((signedCharacter B hB P)^4)
  rw [signed_character_map i h f square B hB b hb sign, map_pow]

end Characters

omit [IsDedekindDomain (Cover d)] [IsDedekindDomain (Cover e)] in
theorem rotation_square (z : k) (hz : z^7=1) (w : l) (hw : w^7=1) (eq : i z=w) :
    (coverMap i h).comp (rotation d z hz).toRingHom=
      (rotation e w hw).toRingHom.comp (coverMap i h) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro p
    change coverMap i h (scaleHom d z hz (algebraMap k[X] _ p))=
      scaleHom e w hw (coverMap i h (algebraMap k[X] _ p))
    rw [AlgHom.commutes,map_base,AlgHom.commutes]
  · change coverMap i h (scaleHom d z hz (x d))=scaleHom e w hw (coverMap i h (x d))
    rw [scale_x,map_mul,map_base,map_C,eq,map_x,scale_x]

theorem rotate_commutes (z : k) (hz : z^7=1) (w : l) (hw : w^7=1) (eq : i z=w)
    (P : ClassGroup (Cover d)) :
    classMap i h (rotateClass z hz P)=rotateClass w hw (classMap i h P) := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  unfold classMap rotateClass
  rw [ClassGroup.map_mk0 (rotation d z hz).toRingHom (rotation d z hz).injective I,
    ClassGroup.map_mk0 (coverMap i h) (coverMap_injective i h) I,
    ClassGroup.map_mk0 (coverMap i h) (coverMap_injective i h) _,
    ClassGroup.map_mk0 (rotation e w hw).toRingHom (rotation e w hw).injective _]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change ((I:Ideal (Cover d)).map _).map _=((I:Ideal (Cover d)).map _).map _
  rw [Ideal.map_map,Ideal.map_map,rotation_square i h z hz w hw eq]

omit [IsDedekindDomain (Cover d)] in
theorem point_generators (a b : k) (hc : a^7=b^2-d) :
    pointIdeal a b hc=Ideal.span {x d-constMap d a,y d-constMap d b} := by
  let J : Ideal (Cover d) := Ideal.span {x d-constMap d a,y d-constMap d b}
  let proj := Ideal.Quotient.mk J
  let c := constMap d
  let ev := pointEvaluation a b hc
  have evx : ev (x d)=a := AdjoinRoot.lift_root ..
  have evc (s : k) : ev (c s)=s := by
    change pointEvaluation a b hc (algebraMap k[X] _ (C s))=_
    rw [pointEvaluation_base,eval_C]
  have evy : ev (y d)=b := by change pointEvaluation a b hc (algebraMap k[X] _ X)=_; rw [pointEvaluation_base,eval_X]
  have tx : proj (x d)=proj (c a) := (Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).mpr
    (Ideal.subset_span (Set.mem_insert _ _))
  have ty : proj (y d)=proj (c b) := (Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).mpr
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have factor : proj=(proj.comp c).comp ev := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro q
        change proj (c q)=proj (c (ev (c q)))
        rw [evc]
      · change proj (y d)=proj (c (ev (y d)))
        rw [evy,ty]
    · change proj (x d)=proj (c (ev (x d)))
      rw [evx,tx]
  apply le_antisymm
  · intro u hzero
    change ev u=0 at hzero
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change proj u=0
    rw [factor,RingHom.comp_apply,hzero,map_zero]
  · apply Ideal.span_le.mpr
    intro u hu
    rcases hu with rfl|eq
    · change ev (x d-c a)=0
      rw [map_sub,evx,evc,sub_self]
    · obtain rfl : u=y d-c b := eq
      change ev (y d-c b)=0
      rw [map_sub,evy,evc,sub_self]

theorem point_class_map (a b : k) (hc : a^7=b^2-d) (a' b' : l) (hc' : a'^7=b'^2-e)
    (ha : i a=a') (hb : i b=b') :
    classMap i h (pointIdealClass a b hc)=pointIdealClass a' b' hc' := by
  rw [pointIdealClass,pointIdealClass,classMap,ClassGroup.map_mk0]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change Ideal.map (coverMap i h) (pointIdeal a b hc)=pointIdeal a' b' hc'
  rw [point_generators,point_generators,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  simp only [map_sub, map_x, map_y, map_const, ha, hb]

#print axioms map_atX
#print axioms ideal_norm_commutes
#print axioms signed_character_map
#print axioms character_map
#print axioms rotate_commutes
#print axioms point_class_map

end
end Proofs.Beal.FortyOneLocalization
