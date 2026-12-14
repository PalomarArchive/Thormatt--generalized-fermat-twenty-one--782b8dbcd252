module

public import Proofs.Beal.VariableCover
import Mathlib.Tactic

/-! # Points and principal divisors on the variable-degree cover

Each affine point defines a nonzero ideal whose relative norm is its ordinate
factor. A split norm on the abscissa line gives a principal relation between
the corresponding point classes, preserving every multiplicity. These
formulas work with either split or nonsplit branch polynomial.
-/

@[expose] public section
namespace Proofs.Beal.VariableCover
open Polynomial
open scoped nonZeroDivisors
noncomputable section

variable {k : Type*} [Field k] {d : k} {q : ℕ}

/-- The ideal of an ordinary rational point on the cyclic cover. -/
def pointEvaluation (a b : k) (hc : a^q=b^2-d) : Cover q d →+* k :=
  AdjoinRoot.lift (evalRingHom b) a (by
    rw [coverPoly,eval₂_sub,eval₂_X_pow,eval₂_C]
    change a^q-(branchPoly d).eval b=0
    simp [branchPoly,hc])

theorem pointEvaluation_base (a b : k) (hc : a^q=b^2-d) (p : k[X]) :
    pointEvaluation a b hc (algebraMap k[X] _ p)=p.eval b := AdjoinRoot.lift_of ..

def pointIdeal (a b : k) (hc : a^q=b^2-d) := RingHom.ker (pointEvaluation a b hc)

section Classes
variable [NeZero q] [IsDedekindDomain (Cover q d)]

theorem pointNorm [CharZero k] (a b : k) (hc : a^q=b^2-d) :
    Ideal.relNorm k[X] (pointIdeal a b hc)=Ideal.span {X-C b} := by
  classical
  let P := pointIdeal a b hc
  let p := RingHom.ker (evalRingHom b)
  have surj : Function.Surjective (pointEvaluation a b hc) :=
    fun t => ⟨algebraMap k[X] _ (C t),(pointEvaluation_base a b hc _).trans (eval_C ..)⟩
  let : P.IsMaximal := RingHom.ker_isMaximal_of_surjective _ surj
  let : p.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun t => ⟨C t,eval_C ..⟩)
  let : P.LiesOver p := ⟨by
    ext aux
    exact (pointEvaluation_base a b hc aux).symm.congr_left⟩
  have deg : P.inertiaDeg k[X]=1 := by
    rw [Ideal.inertiaDeg_eq_of_isMaximal p P]
    let := Ideal.Quotient.field p
    let := Ideal.Quotient.field P
    apply Module.finrank_of_bijective_algebraMap
    refine ⟨FaithfulSMul.algebraMap_injective (k[X] ⧸ p) (Cover q d ⧸ P),?_⟩
    intro u
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective u
    refine ⟨Ideal.Quotient.mk p (C (pointEvaluation a b hc w)),?_⟩
    rw [Ideal.Quotient.algebraMap_mk_of_liesOver]
    apply Ideal.Quotient.eq.mpr
    change pointEvaluation a b hc (_-w)=0
    rw [map_sub,pointEvaluation_base,eval_C,sub_self]
  change Ideal.relNorm k[X] P=_
  rw [Ideal.relNorm_eq_pow_of_isMaximal P p,deg,pow_one]
  exact ker_evalRingHom b

theorem pointNonzero (a b : k) (hc : a^q=b^2-d) : pointIdeal a b hc≠⊥ := by
  intro eq
  have m : algebraMap k[X] (Cover q d) (X-C b)∈pointIdeal a b hc := by
    change pointEvaluation a b hc _=0
    rw [pointEvaluation_base,eval_sub,eval_X,eval_C,sub_self]
  rw [eq,Ideal.mem_bot] at m
  exact (X_sub_C_ne_zero b) ((FaithfulSMul.algebraMap_injective k[X] (Cover q d)) (m.trans (map_zero _).symm))

/-- The point as a nonzero integral ideal, ready to pass to the class group. -/
def pointElement (a b : k) (hc : a^q=b^2-d) : (Ideal (Cover q d))⁰ :=
  ⟨pointIdeal a b hc,mem_nonZeroDivisors_of_ne_zero (pointNonzero a b hc)⟩

def pointIdealClass (a b : k) (hc : a^q=b^2-d) : ClassGroup (Cover q d) :=
  ClassGroup.mk0 (pointElement a b hc)

end Classes

theorem point_generators (a b : k) (hc : a^q=b^2-d) :
    pointIdeal a b hc=Ideal.span {x q d-constMap q d a,y q d-constMap q d b} := by
  let J : Ideal (Cover q d) := Ideal.span {x q d-constMap q d a,y q d-constMap q d b}
  let proj := Ideal.Quotient.mk J
  let c := constMap q d
  let ev := pointEvaluation a b hc
  have evx : ev (x q d)=a := AdjoinRoot.lift_root ..
  have evc (s : k) : ev (c s)=s := by
    change pointEvaluation a b hc (algebraMap k[X] _ (C s))=_
    rw [pointEvaluation_base,eval_C]
  have evy : ev (y q d)=b := by change pointEvaluation a b hc (algebraMap k[X] _ X)=_; rw [pointEvaluation_base,eval_X]
  have tx : proj (x q d)=proj (c a) := (Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).mpr
    (Ideal.subset_span (Set.mem_insert _ _))
  have ty : proj (y q d)=proj (c b) := (Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).mpr
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have factor : proj=(proj.comp c).comp ev := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro aux
        change proj (c aux)=proj (c (ev (c aux)))
        rw [evc]
      · change proj (y q d)=proj (c (ev (y q d)))
        rw [evy,ty]
    · change proj (x q d)=proj (c (ev (x q d)))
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
    · change ev (x q d-c a)=0
      rw [map_sub,evx,evc,sub_self]
    · obtain rfl : u=y q d-c b := eq
      change ev (y q d-c b)=0
      rw [map_sub,evy,evc,sub_self]

theorem ev_const (a b : k) (hc : a^q = b^2-d) (c : k) :
    pointEvaluation a b hc (constMap q d c) = c :=
  (pointEvaluation_base a b hc (C c)).trans (eval_C ..)

theorem ev_y (a b : k) (hc : a^q = b^2-d) :
    pointEvaluation a b hc (y q d) = b :=
  (pointEvaluation_base a b hc X).trans (eval_X ..)

theorem eval_atX (a b : k) (hc : a^q = b^2-d) (p : k[X]) :
    pointEvaluation a b hc (atX q d p) = p.eval a := by
  have eq : (pointEvaluation a b hc).comp (atX q d) = evalRingHom a := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, show atX q d (C c) = constMap q d c from eval₂_C .., ev_const]
      exact (eval_C ..).symm
    · rw [RingHom.comp_apply, show atX q d X = x q d from eval₂_X ..]
      exact (show pointEvaluation a b hc (x q d) = a from AdjoinRoot.lift_root ..).trans
        (eval_X ..).symm
  exact DFunLike.congr_fun eq p

private theorem sup_point (a b : k) (hc : a^q = b^2-d) (f : Cover q d)
    (hf : pointEvaluation a b hc f ≠ 0) : Ideal.span {f} ⊔ pointIdeal a b hc = ⊤ := by
  let g := constMap q d (pointEvaluation a b hc f)⁻¹
  rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
  refine ⟨f*g, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), 1-f*g, ?_, by abel⟩
  change pointEvaluation a b hc (1-f*g) = 0
  rw [map_sub,map_one,map_mul,ev_const, mul_inv_cancel₀ hf, sub_self]

private theorem branch (d : k) : atX q d (X^q + C d) = y q d^2 := by
  simpa only [branchPolynomial, map_neg, sub_neg_eq_add] using atX_branch q d

variable [CharZero k]

/-- The two points over a nonbranch abscissa give the ideal of x−a. -/
theorem ideal_pair (a b : k) (hc : a^q = b^2-d) (hb : b ≠ 0) :
    pointIdeal a b hc * pointIdeal a (-b) (by rw [neg_sq]; exact hc) =
      Ideal.span {atX q d (X-C a)} := by
  have hn : a^q = (-b)^2-d := by rw [neg_sq]; exact hc
  have cop : IsCoprime (pointIdeal a b hc) (pointIdeal a (-b) hn) := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    have top := sup_point a (-b) hn (y q d - constMap q d b) (by
      rw [map_sub,ev_y,ev_const, show -b-b = -(2*b) by ring]
      exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero hb))
    apply top_unique
    rw [← top]
    apply sup_le_sup _ le_rfl
    rw [Ideal.span_le,Set.singleton_subset_iff]
    change pointEvaluation a b hc (y q d - constMap q d b) = 0
    rw [map_sub,ev_y,ev_const,sub_self]
  rw [map_sub, show atX q d X = x q d from eval₂_X ..,
    show atX q d (C a) = constMap q d a from eval₂_C ..]
  apply le_antisymm
  · rw [point_generators, point_generators, Ideal.span_pair_mul_span_pair]
    apply Ideal.span_le.mpr
    rintro z (rfl|rfl|rfl|rfl)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
    apply Ideal.mem_span_singleton.mpr
    have e := branch (q := q) d
    rw [map_add,map_pow,show atX q d X = x q d from eval₂_X ..,
      show atX q d (C d) = constMap q d d from eval₂_C ..] at e
    rw [map_neg, sub_neg_eq_add, mul_comm, ← sq_sub_sq, ← e, ← map_pow,
      show x q d^q + constMap q d d - constMap q d (b^2) = x q d^q - constMap q d (b^2-d) by
        rw [map_sub]; abel, ← hc, map_pow]
    exact sub_dvd_pow_sub_pow _ _ _
  · rw [Ideal.mul_eq_inf_of_isCoprime cop,point_generators,point_generators]
    exact le_inf (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
      (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))

private theorem separate {R : Type*} [CommRing R] {I J F G : Ideal R}
    (prod : F * G = I * J) (hg : G ⊔ I = ⊤) (hf : F ⊔ J = ⊤) : I = F := by
  have aux {P Q A B : Ideal R} (eq : P*Q = A*B) (cop : P ⊔ B = ⊤) : A ≤ P := by
    apply sup_eq_left.mp
    rw [← Ideal.sup_mul_eq_of_coprime_right cop, ← eq, Ideal.sup_mul_right_self]
  exact le_antisymm (aux prod hf) (aux prod.symm ((sup_comm I G).trans hg))

variable {ι : Type*}

private theorem pair_product (s : Multiset ι) (a b : ι → k)
    (hc : ∀ i, (a i)^q = (b i)^2-d) (hb : ∀ i ∈ s, b i ≠ 0) :
    (s.map fun i => pointIdeal (a i) (b i) (hc i)).prod *
      (s.map fun i => pointIdeal (a i) (-(b i)) (by rw [neg_sq]; exact hc i)).prod =
    Ideal.span {atX q d (s.map fun i => X-C (a i)).prod} := by
  rw [← Multiset.prod_map_mul,map_multiset_prod,←Ideal.multiset_prod_span_singleton,
    Multiset.map_map, Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro i hi
  exact ideal_pair _ _ (hc i) (hb i hi)

/-- Nonvanishing of the conjugate selects the intended point in each
fiber. Coprimality with the whole product preserves multiplicities. -/
theorem principal_ideal (s : Multiset ι) (a b : ι → k)
    (hc : ∀ i, (a i)^q = (b i)^2-d) (hb : ∀ i ∈ s, b i ≠ 0)
    (A B : k[X]) {u : k} (hu : u ≠ 0)
    (fac : A^2 - (X^q+C d)*B^2 = C u * (s.map fun i => X-C (a i)).prod)
    (free : ∀ i ∈ s, A.eval (a i) - b i * B.eval (a i) ≠ 0) :
    (s.map fun i => pointIdeal (a i) (b i) (hc i)).prod =
      Ideal.span {atX q d A + y q d * atX q d B} := by
  let J := (s.map fun i => pointIdeal (a i) (-(b i)) (by rw [neg_sq]; exact hc i)).prod
  apply separate (J:=J) (G:=Ideal.span {atX q d A - y q d * atX q d B})
  · have norm := congrArg (atX q d) fac
    rw [map_sub,map_pow,map_mul,branch,map_pow,map_mul, ← mul_pow, sq_sub_sq] at norm
    unfold J
    rw [pair_product s a b hc hb, Ideal.span_singleton_mul_span_singleton, norm,
      Ideal.span_singleton_mul_left_unit (((isUnit_iff_ne_zero.mpr hu).map C).map (atX q d))]
  · apply Ideal.sup_multiset_prod_eq_top
    intro P hp
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hp
    apply sup_point
    rw [map_sub,map_mul,eval_atX,eval_atX,ev_y]
    exact free i hi
  · apply Ideal.sup_multiset_prod_eq_top
    intro P hp
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hp
    apply sup_point
    rw [map_add,map_mul,eval_atX,eval_atX,ev_y,neg_mul, ← sub_eq_add_neg]
    exact free i hi

section Classes

variable [NeZero q] [IsDedekindDomain (Cover q d)]

theorem point_pair (a b : k) (hc : a^q = b^2-d) (hb : b ≠ 0) :
    pointIdealClass a b hc * pointIdealClass a (-b) (by rw [neg_sq]; exact hc) = 1 := by
  rw [pointIdealClass,pointIdealClass, ← map_mul,ClassGroup.mk0_eq_one_iff]
  exact ⟨⟨_,ideal_pair a b hc hb⟩⟩

theorem point_inverse (a b : k) (hc : a^q = b^2-d) (hb : b ≠ 0) :
    pointIdealClass a (-b) (by rw [neg_sq]; exact hc) = (pointIdealClass a b hc)⁻¹ :=
  eq_inv_of_mul_eq_one_right (point_pair a b hc hb)

/-- The full multiset of zeros gives the trivial class. -/
theorem principal (s : Multiset ι) (a b : ι → k)
    (hc : ∀ i, (a i)^q = (b i)^2-d) (hb : ∀ i ∈ s, b i ≠ 0)
    (A B : k[X]) {u : k} (hu : u ≠ 0)
    (fac : A^2 - (X^q+C d)*B^2 = C u * (s.map fun i => X-C (a i)).prod)
    (free : ∀ i ∈ s, A.eval (a i) - b i * B.eval (a i) ≠ 0) :
    (s.map fun i => pointIdealClass (a i) (b i) (hc i)).prod = 1 := by
  let I : ι → (Ideal (Cover q d))⁰ := fun i => pointElement (a i) (b i) (hc i)
  have prod : (s.map fun i => pointIdealClass (a i) (b i) (hc i)).prod =
      ClassGroup.mk0 (s.map I).prod := by
    rw [map_multiset_prod, Multiset.map_map]
    rfl
  rw [prod,ClassGroup.mk0_eq_one_iff]
  refine ⟨⟨atX q d A + y q d * atX q d B, ?_⟩⟩
  change (nonZeroDivisors (Ideal (Cover q d))).subtype (s.map I).prod = _
  rw [map_multiset_prod,Multiset.map_map]
  exact principal_ideal s a b hc hb A B hu fac free

end Classes

#print axioms pointNorm
#print axioms point_generators
#print axioms ideal_pair
#print axioms point_pair
#print axioms point_inverse
#print axioms principal_ideal
#print axioms principal

end
end Proofs.Beal.VariableCover
