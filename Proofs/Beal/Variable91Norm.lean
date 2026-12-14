module

public import Proofs.Beal.VariableRealFactor
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Tactic

/-! # Real norm classes at conductor 13

Reduction of a p-th root above a prime of the real field shows that
the residue field has order at least p − 1. For conductor 13 this
already puts every prime outside the Minkowski bound.
-/

@[expose] public section
namespace Proofs.Beal.Variable91Norm

open NumberField VariableRealFactor NumberField.InfinitePlace
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 900000

variable {p : ℕ} [hp : Fact p.Prime]

private theorem reciprocal {k L : Type*} [Field k] [Fintype k] [Field L] (f : k →+* L)
    (z : L) (hz : z^p = 1) (hs : ∑ i ∈ Finset.range p, z^i = 0)
    (t : k) (ht : f t * z = z^2+1) : p ≤ Fintype.card k + 1 := by
  obtain ⟨r,hchar,n,hr,hcard⟩ := FiniteField.card' k
  let _ : CharP k r := hchar
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : CharP L r := CharP.of_ringHom_of_ne_zero f r hr.ne_zero
  by_cases h1 : z = 1
  · have hzero : (p:L) = 0 := by simpa [h1] using hs
    have he := (Nat.prime_dvd_prime_iff_eq hr hp.out).mp ((CharP.cast_eq_zero_iff L r p).mp hzero)
    rw [hcard,← he]
    exact (Nat.le_self_pow n.ne_zero r).trans (Nat.le_succ _)
  have prim : IsPrimitiveRoot z p := isPrimitiveRoot_of_mem_nthRootsFinset hp.out
    ((Polynomial.mem_nthRootsFinset hp.out.pos 1).mpr hz) h1
  have hn := prim.ne_zero hp.out.ne_zero
  let d := Fintype.card k
  have trace : z+z⁻¹ = f t := by field_simp; linear_combination -ht
  have hf : z^d+(z^d)⁻¹ = z+z⁻¹ := by
    calc
      z^d+(z^d)⁻¹ = (z+z⁻¹)^d := by
        dsimp [d]; rw [hcard,add_pow_expChar_pow,inv_pow]
      _ = z+z⁻¹ := by rw [trace,← map_pow,FiniteField.pow_card]
  have fac : (z^d-z)*(z^d-z⁻¹) = 0 := by
    field_simp at hf ⊢
    linear_combination hf
  have hd : 1 < d := Fintype.one_lt_card
  rcases mul_eq_zero.mp fac with h | h
  · have dv : p ∣ d-1 := by
      apply prim.dvd_of_pow_eq_one
      apply mul_right_cancel₀ hn
      rw [one_mul,← pow_succ,Nat.sub_add_cancel hd.le,sub_eq_zero.mp h]
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hd) dv).trans (by dsimp [d]; omega)
  · apply Nat.le_of_dvd (Nat.succ_pos _)
    apply prim.dvd_of_pow_eq_one
    rw [pow_succ,sub_eq_zero.mp h,inv_mul_cancel₀ hn]

variable {B : Type*} [Field B] [NumberField B] [IsCMField B]

/-- Every nonzero prime in the maximal real field has norm at least p − 1. -/
theorem residue_bound {v : B} (hv : IsPrimitiveRoot v p)
    (I : (Ideal (O B))⁰) (hi : (I : Ideal (O B)).IsPrime) :
    p ≤ (I : Ideal (O B)).absNorm + 1 := by
  let J : Ideal (O B) := I
  have hj : J.IsMaximal := hi.isMaximal (nonZeroDivisors.coe_ne_zero I)
  obtain ⟨P,hp',hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 B) J
  let k := O B ⧸ J
  let L := 𝓞 B ⧸ P
  let _ : Field k := Ideal.Quotient.field J
  let _ : Field L := Ideal.Quotient.field P
  have hn : J.absNorm ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  have hf : Nat.card k ≠ 0 := by simpa [Ideal.absNorm_eq_natCard] using hn
  let _ : Finite k := Nat.finite_of_card_ne_zero hf
  let _ : Fintype k := Fintype.ofFinite k
  let g := Ideal.Quotient.mk P
  let z := g hv.toInteger
  have hz : z^p = 1 := by rw [show z = g _ from rfl,← map_pow,
    hv.toInteger_isPrimitiveRoot.pow_eq_one,map_one]
  have hs : ∑ i ∈ Finset.range p, z^i = 0 := by
    simpa only [map_sum,map_pow,map_zero] using congrArg g
      (hv.toInteger_isPrimitiveRoot.geom_sum_eq_zero hp.out.one_lt)
  have ht : algebraMap (O B) (𝓞 B) (2-delta hv) * hv.toInteger = hv.toInteger^2+1 := by
    apply RingOfIntegers.coe_injective
    rw [map_mul,map_add,map_pow,map_one,← IsScalarTower.algebraMap_apply,
      map_sub,map_ofNat,map_delta,sub_sub_cancel]
    change (v+v⁻¹)*v = v^2+1
    rw [add_mul,inv_mul_cancel₀ (hv.ne_zero hp.out.ne_zero),sq]
  rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  apply reciprocal (algebraMap k L) z hz hs (Ideal.Quotient.mk J (2-delta hv))
  rw [show algebraMap k L (Ideal.Quotient.mk J (2-delta hv)) =
    g (algebraMap (O B) (𝓞 B) (2-delta hv)) from rfl]
  simpa only [map_mul,map_pow,map_add,map_one] using congrArg g ht

scoped instance : Fact (Nat.Prime 13) := ⟨by decide⟩
variable (B) [IsCyclotomicExtension {13} ℚ B]

theorem degree : Module.finrank ℚ (F B) = 6 := by
  have h := Module.finrank_mul_finrank ℚ (F B) B
  rw [Algebra.IsQuadraticExtension.finrank_eq_two (F B) B,IsCyclotomicExtension.Rat.finrank 13 B,
    Nat.totient_prime (by decide)] at h
  omega

theorem discr_le : (discr (F B)).natAbs ≤ 13^5 := by
  have full : (discr B).natAbs = 13^11 := by
    rw [IsCyclotomicExtension.Rat.discr_prime 13 B]
    norm_num
  have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow (F B) (O B) B (𝓞 B)
  rw [Algebra.IsQuadraticExtension.finrank_eq_two,full] at h
  have hs : (discr (F B)).natAbs^2 ∣ 13^11 := h ▸ dvd_mul_left _ _
  obtain ⟨d,_,hd⟩ := (Nat.dvd_prime_pow (p := 13) (by decide)).mp
    ((dvd_pow_self (discr (F B)).natAbs (by decide : 2 ≠ 0)).trans hs)
  rw [hd,← pow_mul] at hs
  have h2 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 13)).mp hs
  rw [hd]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem class_number : classNumber (F B) = 1 := by
  apply classNumber_eq_one_iff.mpr
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hi hM
  have h := residue_bound (IsCyclotomicExtension.zeta_spec 13 ℚ B) I hi
  rw [nrComplexPlaces_eq_zero_iff.mpr inferInstance,degree] at hM
  have hd : |(discr (F B) : ℝ)| ≤ (610 : ℝ)^2 := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast (show (discr (F B)).natAbs ≤ 610^2 from (discr_le B).trans (by decide))
  have hs := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 610)] at hs
  have hl : (12 : ℝ) ≤ Ideal.absNorm (I : Ideal (O B)) := by
    exact_mod_cast (show 12 ≤ Ideal.absNorm (I : Ideal (O B)) by omega)
  norm_num at hM
  exfalso
  linarith

theorem norm_classes (q : ℕ) : NormClasses q B := by
  apply NormClasses.of_real
  rw [class_number]
  exact Nat.coprime_one_right _

#print axioms residue_bound
#print axioms class_number
#print axioms norm_classes

end
end Proofs.Beal.Variable91Norm
