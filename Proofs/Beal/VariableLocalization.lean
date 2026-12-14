module

public import Proofs.Beal.VariableSigned
import Mathlib.Tactic

/-! # Base extension on the cyclic cover of arbitrary degree

A field embedding preserving the parameter induces a map on the affine
coordinate ring and its ideal class group. Relative norms commute with
this map for every ideal. The induced map respects the signed character,
rotation of the abscissa and the classes of affine points.
-/

@[expose] public section
namespace Proofs.Beal.VariableLocalization

open Polynomial VariableCover
open scoped nonZeroDivisors
noncomputable section
variable {k l : Type*} [Field k] [Field l] (q : ℕ) (i : k →+* l) {d : k} {e : l} (h : i d=e)

def coverMap : Cover q d →+* Cover q e :=
  AdjoinRoot.map (mapRingHom i) _ _ (by simp [coverPoly,branchPoly,h])

theorem map_x : coverMap q i h (x q d)=x q e := AdjoinRoot.map_root ..
theorem map_base (p : k[X]) :
    coverMap q i h (algebraMap k[X] _ p)=algebraMap l[X] _ (p.map i) := AdjoinRoot.map_of ..

theorem map_y : coverMap q i h (y q d) = y q e := by
  rw [y, map_base, map_X]
  rfl

theorem map_const (v : k) : coverMap q i h (constMap q d v) = constMap q e (i v) := by
  change coverMap q i h (algebraMap k[X] _ (C v)) = _
  rw [map_base, map_C]
  rfl

theorem map_atX (p : k[X]) : coverMap q i h (atX q d p)=atX q e (p.map i) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,Polynomial.map_add,hf,hg]
  | monomial n c =>
    rw [←C_mul_X_pow_eq_monomial]
    simp only [map_mul,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,map_pow]
    rw [show atX q d (C c)=algebraMap k[X] _ (C c) from eval₂_C ..,
      show atX q d X=x q d from eval₂_X ..,map_base,map_C,map_x,
      show atX q e (C (i c))=algebraMap l[X] _ (C (i c)) from eval₂_C ..,
      show atX q e X=x q e from eval₂_X ..]

theorem map_graph_span (u v : k[X]) :
    (Ideal.span {atX q d u, y q d - atX q d v}).map (coverMap q i h) =
      Ideal.span {atX q e (u.map i), y q e - atX q e (v.map i)} := by
  rw [Ideal.map_span, Set.image_pair, map_sub, map_atX, map_atX, map_y]

variable [NeZero q]

theorem map_basis (j : Fin q) : coverMap q i h (finBasis q d j)=finBasis q e j := by
  rw [basis_val,basis_val,map_pow,map_x]

theorem map_repr (z : Cover q d) (j : Fin q) :
    (finBasis q e).repr (coverMap q i h z) j=((finBasis q d).repr z j).map i := by
  have expand : coverMap q i h z=∑ b, (((finBasis q d).repr z b).map i) • finBasis q e b := by
    conv_lhs => rw [←(finBasis q d).sum_repr z]
    simp only [map_sum,Algebra.smul_def,map_mul,map_base,map_basis]
  rw [expand]
  classical
  simp [Module.Basis.repr_self,Finsupp.single_apply]

theorem coverMap_injective : Function.Injective (coverMap q i h) := by
  intro z w eq
  apply (finBasis q d).repr.injective
  apply Finsupp.ext
  intro j
  apply Polynomial.map_injective i i.injective
  rw [←map_repr q i h,←map_repr q i h,eq]

theorem norm_commutes (z : Cover q d) :
    Algebra.norm l[X] (coverMap q i h z)=(Algebra.norm k[X] z).map i := by
  rw [Algebra.norm_eq_matrix_det (finBasis q d),Algebra.norm_eq_matrix_det (finBasis q e)]
  change _=mapRingHom i _
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro a b
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Algebra.leftMulMatrix_eq_repr_mul]
  change (finBasis q e).repr (coverMap q i h z * finBasis q e b) a=
    ((finBasis q d).repr (z*finBasis q d b) a).map i
  rw [←map_basis q i h,←map_mul,map_repr]

variable [IsDedekindDomain (Cover q d)] [IsDedekindDomain (Cover q e)]

theorem map_norm_le (I : Ideal (Cover q d)) :
    (Ideal.relNorm k[X] I).map (mapRingHom i) ≤ Ideal.relNorm l[X] (I.map (coverMap q i h)) := by
  rw [Ideal.map_relNorm,Ideal.relNorm_apply]
  apply Ideal.span_mono
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨coverMap q i h z,Ideal.mem_map_of_mem _ hz,?_⟩
  simp only [Function.comp_apply,Algebra.intNorm_eq_norm,norm_commutes]
  rfl

/-- Multiplicativity and a complementary ideal upgrade the inclusion of norm
ideals to equality. This allows arbitrary ramification and multiplicities. -/
theorem ideal_norm_commutes (I : Ideal (Cover q d)) :
    (Ideal.relNorm k[X] I).map (mapRingHom i) = Ideal.relNorm l[X] (I.map (coverMap q i h)) := by
  by_cases iz : I=⊥
  · simp [iz]
  obtain ⟨a,ha,an⟩ := Submodule.exists_mem_ne_zero_of_ne_bot iz
  have divides : I ∣ Ideal.span {a} := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr ha)
  obtain ⟨J,hJ⟩ := divides
  have jn : J≠⊥ := by
    intro hj
    rw [hj,Ideal.mul_bot,Ideal.span_singleton_eq_bot] at hJ
    exact an hJ
  let F (H : Ideal (Cover q d)) := (Ideal.relNorm k[X] H).map (mapRingHom i)
  let G (H : Ideal (Cover q d)) := Ideal.relNorm l[X] (H.map (coverMap q i h))
  have prod : F I*F J=G I*G J := by
    simp only [F,G,←Ideal.map_mul,←map_mul,←hJ,Ideal.map_span,Set.image_singleton,
      Ideal.relNorm_singleton,Algebra.intNorm_eq_norm,norm_commutes]
    rfl
  have fj : F J ≠ ⊥ := by
    exact (Ideal.map_eq_bot_iff_of_injective (Polynomial.map_injective i i.injective)).not.mpr
      ((Ideal.relNorm_eq_bot_iff (R:=k[X])).not.mpr jn)
  apply le_antisymm (map_norm_le q i h I)
  change G I ≤ F I
  apply Ideal.dvd_iff_le.mp
  apply (mul_dvd_mul_iff_right fj).mp
  apply Ideal.dvd_iff_le.mpr
  exact (Ideal.mul_mono_right (I:=G I) (map_norm_le q i h J)).trans prod.symm.le

def classMap : ClassGroup (Cover q d) →* ClassGroup (Cover q e) :=
  ClassGroup.map (coverMap q i h) (coverMap_injective q i h)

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

omit [IsDedekindDomain (Cover q d)] in
theorem signed_of_factor (p aux : k[X]⁰) (n : ℕ)
    (fac : (p:k[X])=branchPoly d^n*(aux:k[X])) (free : ¬branchPoly d∣(aux:k[X])) :
    (signedSymbol B hB p:T)=evalRoot B (aux:k[X])/evalRoot (-B) (aux:k[X]) := by
  rw [←signed_unramified B hB aux free]
  apply congrArg Units.val
  have same : symbol (branchPoly d) p=symbol (branchPoly d) aux :=
    Units.ext ((symbol_of_factor _ _ fac free).trans (symbol_of_not_dvd _ _ free).symm)
  simp only [signedSymbol,MonoidHom.div_apply,MonoidHom.comp_apply,same]

omit [IsDedekindDomain (Cover q d)] [IsDedekindDomain (Cover q e)] in
include h square sign in
theorem signed_map (p : k[X]⁰) :
    signedSymbol b hb (mappedPolynomial i p)=
      Units.map f.toMonoidHom (signedSymbol B hB p) := by
  let aux : k[X]⁰ := ⟨branchFreePart (branchPoly d) p,
    mem_nonZeroDivisors_of_ne_zero (branchFreePart_ne_zero _ _)⟩
  have free : ¬branchPoly d∣(aux:k[X]) := not_dvd_branchFreePart _ _
  have fac : (p:k[X])=branchPoly d^multiplicity (branchPoly d) (p:k[X])*(aux:k[X]) :=
    factor_branchFreePart _ _
  have free' : ¬branchPoly e∣(mappedPolynomial i aux:l[X]) := by
    intro hd
    have hz := (branch_kernel b hb _).mpr hd
    change evalRoot b ((aux:k[X]).map i)=0 at hz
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
  rw [signed_of_factor b hb _ (mappedPolynomial i aux) _ mf free',signed_of_factor B hB _ aux _ fac free,
    map_div₀]
  change evalRoot b ((aux:k[X]).map i)/evalRoot (-b) ((aux:k[X]).map i)=_
  rw [←sign,←map_neg,eval_map_commutes i f square,eval_map_commutes i f square]

def powerMap {T U : Type*} [Field T] [Field U] (f : T →+* U) : PowerClasses q T →* PowerClasses q U :=
  QuotientGroup.map _ _ (Units.map f.toMonoidHom) (by
    rintro x ⟨w,rfl⟩
    exact ⟨Units.map f.toMonoidHom w,(map_pow _ _ q).symm⟩)

variable [Fact (Odd q)]

include square sign in
theorem signed_character_map (P : ClassGroup (Cover q d)) :
    signedCharacter q b hb (classMap q i h P) = powerMap q f (signedCharacter q B hB P) := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  rw [classMap, ClassGroup.map_mk0, signedCharacter, signedCharacter,
    ElevenKummerHom.descendIdealHom_mk0, ElevenKummerHom.descendIdealHom_mk0]
  simp only [MonoidHom.comp_apply, idealCharacter, MonoidHom.coe_mk, OneHom.coe_mk]
  let aux := mappedPolynomial i (normGenerator I)
  rw [signed_generator_eq b hb _ aux (by
    change Ideal.relNorm l[X] ((I:Ideal (Cover q d)).map (coverMap q i h))=_
    rw [←ideal_norm_commutes q i h,←span_generator,Ideal.map_span,Set.image_singleton]
    rfl)]
  exact congrArg (QuotientGroup.mk' _) (signed_map i h f square B hB b hb sign (normGenerator I))

include square sign in
theorem character_map (P : ClassGroup (Cover q d)) :
    curveCharacter q b hb (classMap q i h P)=powerMap q f (curveCharacter q B hB P) := by
  change (signedCharacter q b hb (classMap q i h P))^(q/2+1) = powerMap q f ((signedCharacter q B hB P)^(q/2+1))
  rw [signed_character_map q i h f square B hB b hb sign, map_pow]

end Characters

omit [IsDedekindDomain (Cover q d)] [IsDedekindDomain (Cover q e)] in
theorem rotation_square (z : k) (hz : z^q=1) (w : l) (hw : w^q=1) (eq : i z=w) :
    (coverMap q i h).comp (rotation q d z hz).toRingHom=
      (rotation q e w hw).toRingHom.comp (coverMap q i h) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro p
    change coverMap q i h (scaleHom q d z hz (algebraMap k[X] _ p))=
      scaleHom q e w hw (coverMap q i h (algebraMap k[X] _ p))
    rw [AlgHom.commutes,map_base,AlgHom.commutes]
  · change coverMap q i h (scaleHom q d z hz (x q d))=scaleHom q e w hw (coverMap q i h (x q d))
    rw [scale_x,map_mul,map_base,map_C,eq,map_x,scale_x]

theorem rotate_commutes (z : k) (hz : z^q=1) (w : l) (hw : w^q=1) (eq : i z=w)
    (P : ClassGroup (Cover q d)) :
    classMap q i h (rotateClass z hz P)=rotateClass w hw (classMap q i h P) := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  unfold classMap rotateClass
  rw [ClassGroup.map_mk0 (rotation q d z hz).toRingHom (rotation q d z hz).injective I,
    ClassGroup.map_mk0 (coverMap q i h) (coverMap_injective q i h) I,
    ClassGroup.map_mk0 (coverMap q i h) (coverMap_injective q i h) _,
    ClassGroup.map_mk0 (rotation q e w hw).toRingHom (rotation q e w hw).injective _]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change ((I:Ideal (Cover q d)).map _).map _=((I:Ideal (Cover q d)).map _).map _
  rw [Ideal.map_map,Ideal.map_map,rotation_square q i h z hz w hw eq]

theorem point_class_map (a b : k) (hc : a^q=b^2-d) (a' b' : l) (hc' : a'^q=b'^2-e)
    (ha : i a=a') (hb : i b=b') :
    classMap q i h (pointIdealClass a b hc)=pointIdealClass a' b' hc' := by
  rw [pointIdealClass,pointIdealClass,classMap,ClassGroup.map_mk0]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change Ideal.map (coverMap q i h) (pointIdeal a b hc)=pointIdeal a' b' hc'
  rw [point_generators,point_generators,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  simp only [map_sub, map_x, map_y, map_const, ha, hb]

#print axioms map_atX
#print axioms ideal_norm_commutes
#print axioms signed_character_map
#print axioms character_map
#print axioms rotate_commutes
#print axioms point_class_map

end
end Proofs.Beal.VariableLocalization
