module

public import Proofs.Beal.VariableStable
public import Proofs.Beal.VariableSplitFactor
import all Proofs.Beal.VariableStable
import all Proofs.Beal.VariablePoint
import Mathlib.Tactic

/-! # Stable ideals on a cyclic cover with two rational branch points

On x^q = y² − β², the two points above x = 0 are fixed by rotation and
their ideals multiply to (x). Removing both factors from a stable ideal
leaves a stable ideal coprime to (x). Its eigenspaces descend to k[y],
so its class is trivial. The original class is therefore a power of the
class of (0, β), with exponent given by the difference of multiplicities.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitStable

open Polynomial VariableCover VariableCyclic VariableSplitFactor
open scoped nonZeroDivisors
noncomputable section

variable {k : Type*} [Field k] {q : ℕ} [NeZero q] (d r : k) (hr : IsPrimitiveRoot r q)
local notation "ι" => algebraMap k[X] (Cover q d)
local notation "rot" => scaleHom q d r hr.pow_eq_one
local notation "turn" => turnIdeal d r hr

/-- The branch point (0, β) is fixed as an ideal, before passing to classes. -/
theorem turn_point (β : k) (hb : β^2 = d) :
    turn (pointIdeal 0 β (at_branch q hb)) = pointIdeal 0 β (at_branch q hb) := by
  rw [point_generators, map_zero, sub_zero, Ideal.span_insert]
  change (Ideal.span {x q d} ⊔ Ideal.span {y q d - constMap q d β}).map
    (rotation q d r hr.pow_eq_one).toRingHom = _
  rw [Ideal.map_sup]
  change turn (Ideal.span {x q d}) ⊔ turn (Ideal.span {y q d - constMap q d β}) = _
  have own : rot (y q d - constMap q d β) = y q d - constMap q d β := by
    rw [map_sub]
    change rot (ι X) - rot (ι (C β)) = _
    rw [AlgHom.commutes, AlgHom.commutes]
    rfl
  rw [ideal_principal, ideal_principal, own, scale_x,
    Ideal.span_singleton_mul_left_unit
      (((isUnit_iff_ne_zero.mpr (hr.ne_zero (NeZero.ne q))).map C).map ι) _]

variable [IsDedekindDomain (Cover q d)]

/-- The distinguished class in the split case. -/
def generator (q : ℕ) [NeZero q] {d : k} [IsDedekindDomain (Cover q d)]
    (β : k) (hb : β^2 = d) : ClassGroup (Cover q d) :=
  pointIdealClass 0 β (at_branch q hb)

theorem rotate_generator (β : k) (hb : β^2 = d) :
    rotateClass r hr.pow_eq_one (generator q β hb) = generator q β hb := by
  rw [generator, pointIdealClass, rotateClass,
    ClassGroup.map_mk0 (rotation q d r hr.pow_eq_one).toRingHom (rotation q d r hr.pow_eq_one).injective _]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  exact turn_point d r hr β hb

omit [NeZero q] in
/-- Strip the factors at two proper ideals at once by maximizing the residual ideal. -/
private theorem remove_pair (I P Q : Ideal (Cover q d)) (nz : I ≠ ⊥)
    (np : P ≠ ⊤) (nq : Q ≠ ⊤) :
    ∃ (i j : ℕ) (J : Ideal (Cover q d)), I = P^i * Q^j * J ∧ ¬J ≤ P ∧ ¬J ≤ Q := by
  let S : Set (Ideal (Cover q d)) := {J | ∃ i j : ℕ, I = P^i * Q^j * J}
  have hn : S.Nonempty := ⟨I, 0, 0, by simp⟩
  obtain ⟨J, ⟨i, j, eq⟩, mx⟩ := set_has_maximal_iff_noetherian.mpr inferInstance S hn
  have nzJ : J ≠ ⊥ := fun h => nz (by rw [eq, h, Ideal.mul_bot])
  have avoid (T : Ideal (Cover q d)) (nt : T ≠ ⊤) (factor : ∀ V, J = T * V → V ∈ S) :
      ¬J ≤ T := by
    intro le
    obtain ⟨V, hv⟩ := Ideal.dvd_iff_le.mpr le
    have nv : V ≠ ⊥ := fun h => nzJ (by rw [hv, h, Ideal.mul_bot])
    apply mx V (factor V hv)
    refine lt_of_le_of_ne (Ideal.dvd_iff_le.mp ⟨T, hv.trans (mul_comm ..)⟩) ?_
    intro e
    apply nt
    rw [← Ideal.one_eq_top]
    apply mul_right_cancel₀ nv
    rw [← hv, one_mul, e]
  refine ⟨i, j, J, eq, avoid P np ?_, avoid Q nq ?_⟩
  · intro V hv
    exact ⟨i+1, j, by rw [eq, hv, pow_succ]; ac_rfl⟩
  · intro V hv
    exact ⟨i, j+1, by rw [eq, hv, pow_succ]; simp only [mul_assoc]⟩

/-- The only cancellation needed for descent is coprimality with the principal ideal (x). -/
private theorem primitive_principal (J : Ideal (Cover q d)) (cop : IsCoprime J (Ideal.span {x q d}))
    (stable : turn J = J) : J.IsPrincipal := by
  have cancel (a : Cover q d) (n : ℕ) (h : a * x q d^n ∈ J) : a ∈ J := by
    have dvd : J ∣ Ideal.span {a} * Ideal.span {x q d}^n := by
      apply Ideal.dvd_iff_le.mpr
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton,
        Ideal.span_singleton_le_iff_mem]
      exact h
    exact (Ideal.span_singleton_le_iff_mem J).mp
      (Ideal.dvd_iff_le.mp (cop.pow_right.dvd_of_dvd_mul_right dvd))
  have extend : J = (J.comap ι).map ι := by
    apply le_antisymm _ Ideal.map_comap_le
    intro z hz
    rw [← (finBasis q d).sum_repr z]
    apply Ideal.sum_mem
    intro i _
    rw [Algebra.smul_def]
    apply Ideal.mul_mem_right
    apply Ideal.mem_map_of_mem
    exact cancel _ _ (VariableStable.component_mem q d r hr J stable hz i)
  rw [extend]
  exact Submodule.IsPrincipal.map_ringHom ι inferInstance

variable [CharZero k]

/-- Every stable nonzero ideal represents an integral power of the branch class. -/
theorem stable_power (β : k) (hb : β^2 = d) (nz : β ≠ 0) (I : (Ideal (Cover q d))⁰)
    (stable : turn I.val = I.val) :
    ∃ n : ℤ, ClassGroup.mk0 I = (generator q β hb)^n := by
  have hb' : (-β)^2 = d := by rw [neg_sq, hb]
  let P := pointIdeal 0 β (at_branch q hb)
  let Q := pointIdeal 0 (-β) (at_branch q hb')
  have prod : P * Q = Ideal.span {x q d} := by
    have e := ideal_pair 0 β (at_branch q hb) nz
    rw [map_zero, sub_zero, show atX q d X = x q d from eval₂_X ..] at e
    exact e
  have proper (b : k) (h : b^2 = d) : pointIdeal 0 b (at_branch q h) ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one]
    change ¬pointEvaluation 0 b (at_branch q h) 1 = 0
    rw [map_one]
    exact one_ne_zero
  obtain ⟨i, j, J, eq, hp, hq⟩ := remove_pair d I.val P Q (nonZeroDivisors.coe_ne_zero I)
    (proper β hb) (proper (-β) hb')
  have avoid (b : k) (h : b^2 = d) (a : ¬J ≤ pointIdeal 0 b (at_branch q h)) :
      IsCoprime J (pointIdeal 0 b (at_branch q h)) := by
    obtain ⟨f, hf, hne⟩ := Set.not_subset.mp a
    apply Ideal.isCoprime_iff_sup_eq.mpr
    apply top_unique
    rw [← sup_point 0 b (at_branch q h) f hne]
    exact sup_le_sup ((Ideal.span_singleton_le_iff_mem J).mpr hf) le_rfl
  have cop : IsCoprime J (Ideal.span {x q d}) := by
    rw [← prod]
    exact (avoid β hb hp).mul_right (avoid (-β) hb' hq)
  have turnP : turn P = P := turn_point d r hr β hb
  have turnQ : turn Q = Q := turn_point d r hr (-β) hb'
  rw [eq, map_mul, map_mul, map_pow, map_pow, turnP, turnQ] at stable
  have ne : P^i * Q^j ≠ 0 := fun h => nonZeroDivisors.coe_ne_zero I (by rw [eq, h, zero_mul])
  have nj : J ≠ 0 := fun h => nonZeroDivisors.coe_ne_zero I (by rw [eq, h, mul_zero])
  let T : (Ideal (Cover q d))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero nj⟩
  have ht : ClassGroup.mk0 T = 1 := (ClassGroup.mk0_eq_one_iff _).mpr
    (primitive_principal d r hr J cop (mul_left_cancel₀ ne stable))
  have heq : I = (pointElement 0 β (at_branch q hb))^i *
      (pointElement 0 (-β) (at_branch q hb'))^j * T := Subtype.ext eq
  refine ⟨(i : ℤ) - (j : ℤ), ?_⟩
  rw [heq, map_mul, map_mul, map_pow, map_pow, ht, mul_one]
  change pointIdealClass 0 β (at_branch q hb)^i *
    pointIdealClass 0 (-β) (at_branch q hb')^j = _
  rw [point_inverse 0 β (at_branch q hb) nz, generator, zpow_sub, zpow_natCast, zpow_natCast,
    inv_pow]

#print axioms turn_point
#print axioms rotate_generator
#print axioms stable_power

end
end Proofs.Beal.VariableSplitStable
