module

public import Proofs.Beal.FortyOneSlope
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # From the conjugate quotient to a congruence modulo 49

Clear the seventh root's denominator before reducing. The integral power
basis identifies the seventh-power map modulo 7 with substitution of the
seventh power of the generator. One more seventh power lifts this
congruence to 49. -/

@[expose] public section
namespace Proofs.Beal.FortyOneFrobenius

open NumberField Polynomial FortyOneSlope
noncomputable section

private theorem lift_seventh {R : Type*} [CommRing R] {x y : R}
    (h : (7 : R) ∣ x-y) : (49 : R) ∣ x^7-y^7 := by
  have hs : (49 : R) = 7^2 := by ring
  have hd := (show Nat.Prime 7 by decide).dvd_add_pow_sub_pow_of_dvd (x-y) y
    (r := (49 : R)) (by
      rw [hs]
      exact (pow_dvd_pow_of_dvd h 2).trans (pow_dvd_pow _ (by decide : 2 ≤ 7)))
    (by
      rw [hs, pow_two]
      exact mul_dvd_mul (by simp) h)
  rwa [sub_add_cancel] at hd

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {41} ℚ K]
variable {z : K} (hz : IsPrimitiveRoot z 41)

omit [IsCyclotomicExtension {41} ℚ K] in
private theorem minpoly_generator :
    minpoly ℤ hz.toInteger = cyclotomic 41 ℤ := by
  rw [← minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective (𝓞 K) K)]
  exact (cyclotomic_eq_minpoly hz (by decide)).symm

private def sigma : 𝓞 K →ₐ[ℤ] 𝓞 K :=
  hz.integralPowerBasis.lift (hz.toInteger^7) (by
    rw [hz.integralPowerBasis_gen, minpoly_generator hz, aeval_def,
      eval₂_eq_eval_map, map_cyclotomic]
    exact (hz.toInteger_isPrimitiveRoot.pow_of_coprime 7 (by decide)).isRoot_cyclotomic
      (by decide))

private theorem sigma_gen : sigma hz hz.toInteger = hz.toInteger^7 := by
  unfold sigma
  exact (congrArg _ hz.integralPowerBasis_gen.symm).trans (PowerBasis.lift_gen ..)

private theorem frobenius_mod_seven (x : 𝓞 K) : (7 : 𝓞 K) ∣ x^7 - sigma hz x := by
  let I := Ideal.span {(7 : 𝓞 K)}
  let R := 𝓞 K ⧸ I
  let red : 𝓞 K →+* R := Ideal.Quotient.mk I
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change red (x^7 - sigma hz x) = 0
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : CharP R 7 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 7)).mpr (by
    change (7 : R) = 0
    rw [← map_ofNat red 7]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
  have same : (frobenius R 7).comp red = red.comp (sigma hz).toRingHom := by
    have hgen := hz.integralPowerBasis.algHom_ext
      (f := ((frobenius R 7).comp red).toIntAlgHom)
      (g := (red.comp (sigma hz).toRingHom).toIntAlgHom) (by
        rw [hz.integralPowerBasis_gen]
        change (red hz.toInteger)^7 = red (sigma hz hz.toInteger)
        rw [sigma_gen, map_pow])
    exact congrArg AlgHom.toRingHom hgen
  rw [map_sub, map_pow, sub_eq_zero]
  exact DFunLike.congr_fun same x

private theorem generator_difference : hz.toInteger^7 - hz.toInteger ∣ (41 : 𝓞 K) := by
  let : Fact (Nat.Prime 41) := ⟨by decide⟩
  have hd := (hz.pow_of_coprime 6 (by decide)).toInteger_sub_one_dvd_prime'
  have ht : (hz.pow_of_coprime 6 (by decide)).toInteger = hz.toInteger^6 := Subtype.ext rfl
  have hu := hz.toInteger_isPrimitiveRoot.isUnit (by decide : 41 ≠ 0)
  rw [show hz.toInteger^7 - hz.toInteger = hz.toInteger * (hz.toInteger^6-1) by ring,
    hu.mul_left_dvd]
  simpa only [ht, Nat.cast_ofNat] using hd

-- A common divisor of 7 and v divides σ(v)−v = a(z⁷−z).
-- Since a is coprime to v and z⁷−z divides 41, the Bézout relation follows.
private theorem denominator_coprime {a b : ℤ} (hab : IsCoprime a b) :
    IsCoprime (7 : 𝓞 K) (b+a*hz.toInteger) := by
  let t := hz.toInteger
  let v : 𝓞 K := b+a*t
  obtain ⟨r, s, hrs⟩ : IsCoprime (a : 𝓞 K) v := hab.intCast.add_mul_left_right t
  obtain ⟨w, hw⟩ := generator_difference hz
  obtain ⟨k, hk⟩ := frobenius_mod_seven hz v
  have hs : sigma hz v = v + a*(t^7-t) := by
    dsimp only [v, t]
    rw [map_add, map_intCast, map_mul, map_intCast, sigma_gen]
    ring
  rw [hs] at hk
  change (41 : 𝓞 K) = (t^7 - t)*w at hw
  change IsCoprime (7 : 𝓞 K) v
  refine ⟨6+r*w*k, -(r*w*(v^6-1)+s*41), ?_⟩
  linear_combination -41*hrs + r*a*hw - r*w*hk

omit [IsCyclotomicExtension {41} ℚ K] [NumberField K] in
private theorem clear_denominator {u v : 𝓞 K}
    (h : ∃ y : K, (u : K) / v = y^7) : ∃ w : 𝓞 K, w^7 = u*v^6 := by
  obtain ⟨y, hy⟩ := h
  have eq : (y*(v : K))^7 = (u : K)*(v : K)^6 := by
    rw [mul_pow, ← hy]
    by_cases hv : (v : K) = 0
    · simp [hv]
    rw [pow_succ' (v : K) 6, ← mul_assoc, div_mul_cancel₀ _ hv]
  have hi : IsIntegral ℤ (y*(v : K)) := by
    apply IsIntegral.of_pow (by decide : 0 < 7)
    rw [eq]
    exact u.isIntegral_coe.mul (v.isIntegral_coe.pow 6)
  exact ⟨⟨_, hi⟩, Subtype.ext eq⟩

-- Compare the two lifted congruences for w⁷ = uv⁶ and v⁷, then cancel v⁴².
private theorem integral_cross {u v : 𝓞 K} (hv : IsCoprime (7 : 𝓞 K) v)
    (hy : ∃ y : K, (u : K)/v = y^7) :
    (49 : 𝓞 K) ∣ u^7 * sigma hz v - v^7 * sigma hz u := by
  obtain ⟨w, hw⟩ := clear_denominator hy
  have h₁ := lift_seventh (frobenius_mod_seven hz w)
  rw [← map_pow, hw, map_mul, map_pow, mul_pow] at h₁
  have h₂ := lift_seventh (frobenius_mod_seven hz v)
  have cop : IsCoprime (49 : 𝓞 K) (v^42) := by
    rw [show (49 : 𝓞 K) = 7^2 by ring]
    exact hv.pow
  apply cop.dvd_of_dvd_mul_left
  convert dvd_sub (dvd_mul_of_dvd_left h₁ (sigma hz v))
    (dvd_mul_of_dvd_left h₂ (sigma hz u)) using 1
  ring

private theorem short_polynomial {f : ℤ[X]} (hd : f.natDegree ≤ 14)
    (h : (49 : 𝓞 K) ∣ aeval hz.toInteger f) :
    f.map (Int.castRingHom (ZMod 49)) = 0 := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨g, hg⟩ := hz.integralPowerBasis.exists_eq_aeval' x
  rw [hz.integralPowerBasis_gen] at hg
  have he : aeval hz.toInteger (f - 49*g) = 0 := by
    rw [map_sub, map_mul, map_ofNat, ← hg, hx, sub_self]
  have hdiv := minpoly.isIntegrallyClosed_dvd hz.toInteger.isIntegral he
  rw [minpoly_generator hz] at hdiv
  have red := Polynomial.map_dvd (Int.castRingHom (ZMod 49)) hdiv
  have zero : (49 : (ZMod 49)[X]) = 0 := by
    rw [← map_ofNat (C : ZMod 49 →+* (ZMod 49)[X]) 49,
      show (49 : ZMod 49) = 0 by decide, C_0]
  rw [map_cyclotomic, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat,
    zero, zero_mul, sub_zero] at red
  let : Fact (1 < (49 : ℕ)) := ⟨by decide⟩
  by_contra hn
  have hle := (cyclotomic.monic 41 (ZMod 49)).natDegree_le_of_dvd hn red
  rw [natDegree_cyclotomic] at hle
  exact (by decide : ¬ Nat.totient 41 ≤ 14) (hle.trans (natDegree_map_le.trans hd))

include hz in
/-- A seventh power of the conjugate quotient forces the coefficientwise
Frobenius congruence for the slope test in the signature (41, 41, 7). -/
theorem crossDifference_zero {a b : ℤ} (hab : IsCoprime a b)
    (hy : ∃ y : K, ((a : K)+b*z)/((b : K)+a*z) = y^7) :
    crossDifference (a : ZMod 49) b = 0 := by
  let u : 𝓞 K := a+b*hz.toInteger
  let v : 𝓞 K := b+a*hz.toInteger
  have h := integral_cross hz (u := u) (v := v) (denominator_coprime hz hab) hy
  let f : ℤ[X] := (C a+C b*X)^7*(C b+C a*X^7) - (C b+C a*X)^7*(C a+C b*X^7)
  have hd : f.natDegree ≤ 14 := by
    unfold f
    compute_degree!
  have hv : (49 : 𝓞 K) ∣ aeval hz.toInteger f := by
    dsimp only [u, v] at h
    simp only [map_add, map_mul, map_intCast, sigma_gen] at h
    simpa only [f, map_sub, map_mul, map_add, map_pow, aeval_C, aeval_X,
      algebraMap_int_eq, Int.coe_castRingHom] using h
  simpa only [f, crossDifference, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_add, map_C, map_X, Int.coe_castRingHom] using short_polynomial hz hd hv

#print axioms crossDifference_zero

end
end Proofs.Beal.FortyOneFrobenius
