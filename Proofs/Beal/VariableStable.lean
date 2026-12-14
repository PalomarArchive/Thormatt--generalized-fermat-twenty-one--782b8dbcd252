module

public import Proofs.Beal.VariableCyclic
import Mathlib.Tactic

/-! # Descent of rotation-stable ideals

For the cyclic cover x^q = y² − d assume the branch polynomial is irreducible.
An ideal stable under rotation splits into the q eigenspaces. After
removing the common factor at x = 0 the ideal is extended from k[y].
-/

@[expose] public section
namespace Proofs.Beal.VariableStable

open Polynomial VariableCover VariableCyclic
open scoped nonZeroDivisors
noncomputable section

variable {k : Type*} [Field k] (q : ℕ) [NeZero q] (d r : k) (hr : IsPrimitiveRoot r q)
local notation "ι" => algebraMap k[X] (Cover q d)
local notation "rot" => scaleHom q d r hr.pow_eq_one
local notation "turn" => turnIdeal d r hr
local notation "D" => AdjoinRoot (branchPoly d)

variable [Fact (Irreducible (branchPoly d))]

/-- The unique branch residue field is quadratic over the constants. -/
def residue : Cover q d →+* D :=
  specialize q (d := d) (AdjoinRoot.mk (branchPoly d)) AdjoinRoot.mk_self

theorem residue_base (p : k[X]) : residue q d (ι p) = AdjoinRoot.mk (branchPoly d) p := by
  rw [residue, specialize, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

theorem residue_x : residue q d (x q d) = 0 := by
  rw [residue, specialize, x, AdjoinRoot.lift_root]

theorem residue_const (a : k) : residue q d (constMap q d a) = algebraMap k D a :=
  residue_base q d (C a)

theorem residue_turn (a : Cover q d) : residue q d (rot a) = residue q d a := by
  induction a using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p aux hp hq => simp only [map_add,hp,hq]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      change residue q d (rot (ι a * x q d ^ n)) = _
      rw [map_mul, AlgHom.commutes, map_pow, scale_x]
      change residue q d (ι a * (ι (C r) * x q d)^n) = residue q d (ι a * x q d^n)
      simp only [map_mul, map_pow, residue_x, mul_zero]

theorem residue_eq_zero (a : Cover q d) : residue q d a = 0 ↔ x q d ∣ a := by
  constructor
  · exact x_dvd_of_specialize_zero q (d := d) (AdjoinRoot.mk (branchPoly d)) AdjoinRoot.mk_self
      (fun _ h => AdjoinRoot.mk_eq_zero.mp h)
  · rintro ⟨z, rfl⟩
    rw [map_mul, residue_x, zero_mul]

theorem residue_surjective : Function.Surjective (residue q d) := by
  intro z
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  exact ⟨ι p, residue_base q d p⟩

theorem branch_maximal : (Ideal.span {x q d}).IsMaximal := by
  have h : Ideal.span {x q d} = RingHom.ker (residue q d) := by
    ext a
    rw [Ideal.mem_span_singleton, RingHom.mem_ker, residue_eq_zero]
  rw [h]
  exact RingHom.ker_isMaximal_of_surjective _ (residue_surjective q d)

/-- An ideal meeting the complement of the branch prime is saturated for x. -/
theorem cancel_branch (J : Ideal (Cover q d)) (prim : ¬J ≤ Ideal.span {x q d})
    {a : Cover q d} (h : a * x q d ∈ J) : a ∈ J := by
  obtain ⟨v, hv, nv⟩ := Set.not_subset.mp prim
  have nz : residue q d v ≠ 0 := by
    rw [Ne, residue_eq_zero]
    exact fun he => nv (Ideal.mem_span_singleton.mpr he)
  obtain ⟨w, hw⟩ := residue_surjective q d (residue q d v)⁻¹
  obtain ⟨u, hu⟩ := (residue_eq_zero q d (1 - v*w)).mp (by
    rw [map_sub, map_one, map_mul, hw, mul_inv_cancel₀ nz, sub_self])
  rw [show a = (a*x q d)*u + a*w*v by linear_combination a*hu]
  exact J.add_mem (J.mul_mem_right _ h) (J.mul_mem_left _ hv)

omit [Fact (Irreducible (branchPoly d))] in
private theorem component_mem (J : Ideal (Cover q d)) (stable : turn J = J)
    {z : Cover q d} (hz : z ∈ J) (i : Fin q) :
    ι ((finBasis q d).repr z i) * x q d^i.val ∈ J := by
  classical
  let B := finBasis q d
  let V := Matrix.vandermonde (fun n : Fin q => r^n.val)
  have nonsing : V.det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (fun a b he => Fin.ext (hr.pow_inj a.isLt b.isLt he))
  have inverse : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr nonsing)
  let t (j : Fin q) := ι (B.repr z j) * x q d^j.val
  have eval (n : Fin q) : (rot^n.val) z = ∑ j, constMap q d (V n j) * t j := by
    conv_lhs => rw [← B.sum_repr z]
    simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes]
    apply Finset.sum_congr rfl
    intro j _
    rw [show B j = x q d^j.val from basis_val q d j, map_pow, rot_x d r hr, mul_pow,
      ← map_pow, ← map_pow]
    simp only [V, Matrix.vandermonde_apply, t, constMap, RingHom.comp_apply]
    exact mul_left_comm _ _ _
  have rotate_mem (n : ℕ) : (rot^n) z ∈ J := by
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      rw [pow_succ', AlgHom.mul_apply]
      have h : rot ((rot^n) z) ∈ turn J :=
        Ideal.mem_map_of_mem (rotation q d r hr.pow_eq_one).toRingHom ih
      rwa [stable] at h
  have project : ∑ n : Fin q, constMap q d (V⁻¹ i n) * (rot^n.val) z = t i := by
    simp_rw [eval, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, inverse, Matrix.one_apply]
    simp
  change t i ∈ J
  rw [← project]
  exact J.sum_mem fun n _ => J.mul_mem_left _ (rotate_mem n.val)

/-- A primitive stable ideal is the extension of its contraction. -/
theorem primitive_extended (J : Ideal (Cover q d)) (prim : ¬J ≤ Ideal.span {x q d})
    (stable : turn J = J) : J = (J.comap ι).map ι := by
  apply le_antisymm _ (Ideal.map_comap_le)
  intro z hz
  have cancel (a : Cover q d) (n : ℕ) (h : a * x q d^n ∈ J) : a ∈ J := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ, ← mul_assoc] at h
      exact ih (cancel_branch q d J prim h)
  rw [← (finBasis q d).sum_repr z]
  apply Ideal.sum_mem
  intro i _
  rw [Algebra.smul_def]
  apply Ideal.mul_mem_right
  apply Ideal.mem_map_of_mem
  exact cancel _ _ (component_mem q d r hr J stable hz i)

variable [IsDedekindDomain (Cover q d)]

/-- Extract the largest common power of x from an integral ideal. -/
theorem remove_branch (I : Ideal (Cover q d)) (nz : I ≠ ⊥) :
    ∃ (n : ℕ) (J : Ideal (Cover q d)), I = Ideal.span {x q d}^n * J ∧ ¬J ≤ Ideal.span {x q d} := by
  let p := Ideal.span {x q d}
  let S : Set (Ideal (Cover q d)) := {J | ∃ n : ℕ, I = p^n * J}
  have hn : S.Nonempty := ⟨I, 0, by rw [pow_zero, one_mul]⟩
  obtain ⟨J, ⟨n, hn⟩, maximal⟩ := set_has_maximal_iff_noetherian.mpr inferInstance S hn
  refine ⟨n, J, hn, ?_⟩
  intro le
  obtain ⟨K, hk⟩ := Ideal.dvd_iff_le.mpr le
  have kn : K ≠ ⊥ := fun h => nz (by rw [hn, hk, h, Ideal.mul_bot, Ideal.mul_bot])
  apply maximal K ⟨n+1, by rw [hn, hk, pow_succ, mul_assoc]⟩
  refine lt_of_le_of_ne (Ideal.dvd_iff_le.mp ⟨p, hk.trans (mul_comm ..)⟩) ?_
  intro eq
  apply (branch_maximal q d).ne_top
  rw [← Ideal.one_eq_top]
  apply mul_right_cancel₀ kn
  rw [← hk, one_mul, eq]

theorem primitive_representative (P : ClassGroup (Cover q d)) :
    ∃ I : (Ideal (Cover q d))⁰, ClassGroup.mk0 I = P ∧ ¬ (I : Ideal (Cover q d)) ≤ Ideal.span {x q d} := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  obtain ⟨n,J,eq,prim⟩ := remove_branch q d _ (nonZeroDivisors.coe_ne_zero I)
  have nj : J ≠ ⊥ := fun h => prim (h ▸ bot_le)
  rw [Ideal.span_singleton_pow] at eq
  let w := ElevenKummerHom.principalIdeal (x q d ^ n) (pow_ne_zero _ (x_ne_zero q d))
  let K : (Ideal (Cover q d))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero nj⟩
  have he : I = w*K := Subtype.ext eq
  have hw : ClassGroup.mk0 w = 1 := (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨_,rfl⟩⟩
  exact ⟨K, by rw [he, map_mul, hw, one_mul], prim⟩

/-- Every invariant integral ideal is principal, including ideals supported
at the branch prime. -/
theorem stable_principal (I : Ideal (Cover q d)) (stable : turn I = I) : I.IsPrincipal := by
  by_cases nz : I = ⊥
  · rw [nz]
    infer_instance
  obtain ⟨n,J,eq,prim⟩ := remove_branch q d I nz
  have t : turn (Ideal.span {x q d}) = Ideal.span {x q d} := by
    rw [ideal_principal, scale_x]
    exact Ideal.span_singleton_mul_left_unit
      (((isUnit_iff_ne_zero.mpr (hr.ne_zero (NeZero.ne q))).map C).map ι) _
  rw [eq, map_mul, map_pow, t] at stable
  have ne : Ideal.span {x q d} ^ n ≠ 0 := by
    intro he
    exact nz (by rw [eq, he, zero_mul]; rfl)
  have ext := primitive_extended q d r hr J prim (mul_left_cancel₀ ne stable)
  rw [eq, Ideal.span_singleton_pow, ext]
  have ip : ((J.comap ι).map ι).IsPrincipal :=
    Submodule.IsPrincipal.map_ringHom ι inferInstance
  obtain ⟨a, ha⟩ := ip.principal
  rw [ha, Ideal.submodule_span_eq, Ideal.span_singleton_mul_span_singleton]
  exact ⟨⟨_, rfl⟩⟩

#print axioms primitive_extended
#print axioms primitive_representative
#print axioms stable_principal

end
end Proofs.Beal.VariableStable
