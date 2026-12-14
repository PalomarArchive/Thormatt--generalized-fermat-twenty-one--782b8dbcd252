module

public import Proofs.Beal.FortyOneLocalization
import Mathlib.Tactic

/-! # Principal divisors on the septic curve from a split norm

For f = A(x) + y B(x), the norm to the abscissa line is
A² − (X⁷ + d) B². If this norm splits and the conjugate function
is nonzero at the indicated points, the ideal of f is exactly the
product of the point ideals, including all repetitions.
-/

@[expose] public section
namespace Proofs.Beal.FortyOnePrincipal

open Polynomial FortyOneCover
open FortyOneLocalization (point_generators)
open scoped nonZeroDivisors
noncomputable section

variable {k : Type*} [Field k] {d : k}

private theorem ev_const (a b : k) (hc : a^7 = b^2-d) (c : k) :
    pointEvaluation a b hc (constMap d c) = c :=
  (pointEvaluation_base a b hc (C c)).trans (eval_C ..)

private theorem ev_y (a b : k) (hc : a^7 = b^2-d) :
    pointEvaluation a b hc (y d) = b :=
  (pointEvaluation_base a b hc X).trans (eval_X ..)

theorem eval_atX (a b : k) (hc : a^7 = b^2-d) (p : k[X]) :
    pointEvaluation a b hc (atX d p) = p.eval a := by
  have eq : (pointEvaluation a b hc).comp (atX d) = evalRingHom a := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, show atX d (C c) = constMap d c from eval₂_C .., ev_const]
      exact (eval_C ..).symm
    · rw [RingHom.comp_apply, show atX d X = x d from eval₂_X ..]
      exact (show pointEvaluation a b hc (x d) = a from AdjoinRoot.lift_root ..).trans
        (eval_X ..).symm
  exact DFunLike.congr_fun eq p

private theorem sup_point (a b : k) (hc : a^7 = b^2-d) (f : Cover d)
    (hf : pointEvaluation a b hc f ≠ 0) : Ideal.span {f} ⊔ pointIdeal a b hc = ⊤ := by
  let g := constMap d (pointEvaluation a b hc f)⁻¹
  rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
  refine ⟨f*g, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), 1-f*g, ?_, by abel⟩
  change pointEvaluation a b hc (1-f*g) = 0
  rw [map_sub,map_one,map_mul,ev_const, mul_inv_cancel₀ hf, sub_self]

private theorem branch (d : k) : atX d (X^7 + C d) = y d^2 := by
  simpa only [branchPolynomial, map_neg, sub_neg_eq_add] using atX_branch d

variable [CharZero k]

/-- The two points over a nonbranch abscissa give the ideal of x−a. -/
theorem ideal_pair (a b : k) (hc : a^7 = b^2-d) (hb : b ≠ 0) :
    pointIdeal a b hc * pointIdeal a (-b) (by rw [neg_sq]; exact hc) =
      Ideal.span {atX d (X-C a)} := by
  have hn : a^7 = (-b)^2-d := by rw [neg_sq]; exact hc
  have cop : IsCoprime (pointIdeal a b hc) (pointIdeal a (-b) hn) := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    have top := sup_point a (-b) hn (y d - constMap d b) (by
      rw [map_sub,ev_y,ev_const, show -b-b = -(2*b) by ring]
      exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero hb))
    apply top_unique
    rw [← top]
    apply sup_le_sup _ le_rfl
    rw [Ideal.span_le,Set.singleton_subset_iff]
    change pointEvaluation a b hc (y d - constMap d b) = 0
    rw [map_sub,ev_y,ev_const,sub_self]
  rw [map_sub, show atX d X = x d from eval₂_X ..,
    show atX d (C a) = constMap d a from eval₂_C ..]
  apply le_antisymm
  · rw [point_generators, point_generators, Ideal.span_pair_mul_span_pair]
    apply Ideal.span_le.mpr
    rintro z (rfl|rfl|rfl|rfl)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
    apply Ideal.mem_span_singleton.mpr
    have e := branch d
    rw [map_add,map_pow,show atX d X = x d from eval₂_X ..,
      show atX d (C d) = constMap d d from eval₂_C ..] at e
    rw [map_neg, sub_neg_eq_add, mul_comm, ← sq_sub_sq, ← e, ← map_pow,
      show x d^7 + constMap d d - constMap d (b^2) = x d^7 - constMap d (b^2-d) by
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
    (hc : ∀ i, (a i)^7 = (b i)^2-d) (hb : ∀ i ∈ s, b i ≠ 0) :
    (s.map fun i => pointIdeal (a i) (b i) (hc i)).prod *
      (s.map fun i => pointIdeal (a i) (-(b i)) (by rw [neg_sq]; exact hc i)).prod =
    Ideal.span {atX d (s.map fun i => X-C (a i)).prod} := by
  rw [← Multiset.prod_map_mul,map_multiset_prod,←Ideal.multiset_prod_span_singleton,
    Multiset.map_map, Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro i hi
  exact ideal_pair _ _ (hc i) (hb i hi)

/-- Nonvanishing of the conjugate selects the intended point in each
fiber. Coprimality with the whole product preserves multiplicities. -/
theorem principal_ideal (s : Multiset ι) (a b : ι → k)
    (hc : ∀ i, (a i)^7 = (b i)^2-d) (hb : ∀ i ∈ s, b i ≠ 0)
    (A B : k[X]) {u : k} (hu : u ≠ 0)
    (fac : A^2 - (X^7+C d)*B^2 = C u * (s.map fun i => X-C (a i)).prod)
    (free : ∀ i ∈ s, A.eval (a i) - b i * B.eval (a i) ≠ 0) :
    (s.map fun i => pointIdeal (a i) (b i) (hc i)).prod =
      Ideal.span {atX d A + y d * atX d B} := by
  let J := (s.map fun i => pointIdeal (a i) (-(b i)) (by rw [neg_sq]; exact hc i)).prod
  apply separate (J:=J) (G:=Ideal.span {atX d A - y d * atX d B})
  · have norm := congrArg (atX d) fac
    rw [map_sub,map_pow,map_mul,branch,map_pow,map_mul, ← mul_pow, sq_sub_sq] at norm
    unfold J
    rw [pair_product s a b hc hb, Ideal.span_singleton_mul_span_singleton, norm,
      Ideal.span_singleton_mul_left_unit (((isUnit_iff_ne_zero.mpr hu).map C).map (atX d))]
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

variable [IsDedekindDomain (Cover d)]

theorem point_pair (a b : k) (hc : a^7 = b^2-d) (hb : b ≠ 0) :
    pointIdealClass a b hc * pointIdealClass a (-b) (by rw [neg_sq]; exact hc) = 1 := by
  rw [pointIdealClass,pointIdealClass, ← map_mul,ClassGroup.mk0_eq_one_iff]
  exact ⟨⟨_,ideal_pair a b hc hb⟩⟩

theorem point_inverse (a b : k) (hc : a^7 = b^2-d) (hb : b ≠ 0) :
    pointIdealClass a (-b) (by rw [neg_sq]; exact hc) = (pointIdealClass a b hc)⁻¹ :=
  eq_inv_of_mul_eq_one_right (point_pair a b hc hb)

/-- The full multiset of zeros gives the trivial class. -/
theorem principal (s : Multiset ι) (a b : ι → k)
    (hc : ∀ i, (a i)^7 = (b i)^2-d) (hb : ∀ i ∈ s, b i ≠ 0)
    (A B : k[X]) {u : k} (hu : u ≠ 0)
    (fac : A^2 - (X^7+C d)*B^2 = C u * (s.map fun i => X-C (a i)).prod)
    (free : ∀ i ∈ s, A.eval (a i) - b i * B.eval (a i) ≠ 0) :
    (s.map fun i => pointIdealClass (a i) (b i) (hc i)).prod = 1 := by
  let I : ι → (Ideal (Cover d))⁰ := fun i =>
    ⟨pointIdeal (a i) (b i) (hc i), mem_nonZeroDivisors_of_ne_zero (pointNonzero _ _ (hc i))⟩
  have prod : (s.map fun i => pointIdealClass (a i) (b i) (hc i)).prod =
      ClassGroup.mk0 (s.map I).prod := by
    rw [map_multiset_prod, Multiset.map_map]
    rfl
  rw [prod,ClassGroup.mk0_eq_one_iff]
  refine ⟨⟨atX d A + y d * atX d B, ?_⟩⟩
  change (nonZeroDivisors (Ideal (Cover d))).subtype (s.map I).prod = _
  rw [map_multiset_prod,Multiset.map_map]
  exact principal_ideal s a b hc hb A B hu fac free

end Classes

#print axioms ideal_pair
#print axioms point_pair
#print axioms point_inverse
#print axioms principal_ideal
#print axioms principal

end
end Proofs.Beal.FortyOnePrincipal
