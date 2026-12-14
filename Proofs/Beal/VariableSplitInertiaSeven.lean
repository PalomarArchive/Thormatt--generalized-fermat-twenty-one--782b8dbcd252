module

public import Proofs.Beal.VariableR203OrbitUnits
public import Proofs.Beal.VariableExceptional
import Mathlib.Tactic

/-! # Inertia and conjugate valuations for the involution at 7

The involution fixes the 29th roots of unity. The conductor argument then
fixes valuations over 7. At other primes we transport each valuation to the
prime obtained by pulling back its ideal.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitInertiaSeven
open NumberField IsDedekindDomain VariableR203OrbitUnits
noncomputable section
set_option maxHeartbeats 800000

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ
local instance : IsCyclotomicExtension {7 * 29} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

variable {j : E ≃+* E} (hj : j generator = generator^146)

include hj in
theorem involutive : Function.Involutive j := by
  have e : (j.trans j).toRingHom.toRatAlgHom = AlgHom.id ℚ E := by
    apply (generator_primitive.powerBasis ℚ).algHom_ext
    rw [generator_primitive.powerBasis_gen ℚ]
    change j (j generator) = generator
    rw [hj,map_pow,hj,←pow_mul]
    exact (pow_eq_pow_of_modEq (by decide : 146*146 ≡ 1 [MOD 203])
      generator_primitive.pow_eq_one).trans (pow_one _)
  exact fun a => DFunLike.congr_fun e a

include hj in
theorem fixed : j (generator^7) = generator^7 := by
  rw [map_pow,hj,←pow_mul]
  exact pow_eq_pow_of_modEq (by decide : 146*7 ≡ 7 [MOD 203]) generator_primitive.pow_eq_one

private theorem prim : IsPrimitiveRoot (generator^7) 29 :=
  generator_primitive.pow (by decide) (by decide)

include hj in
theorem inertia (v : HeightOneSpectrum O) (hv : (7:O) ∈ v.asIdeal) :
    v.asIdeal.map (RingOfIntegers.mapRingEquiv j) = v.asIdeal :=
  VariableExceptional.exceptional_ideal (p := 7) j prim (fixed hj) v hv

include hj in
theorem valuation (v : HeightOneSpectrum O) (hv : (7:O) ∈ v.asIdeal) (x : E) :
    v.valuation E (j x) = v.valuation E x :=
  VariableExceptional.exceptional_valuation (p := 7) j prim (fixed hj) v hv x

/-- Pullback of a normalized valuation under an automorphism. -/
theorem transport {K : Type*} [Field K] [NumberField K] (σ : K ≃+* K)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ w : HeightOneSpectrum (𝓞 K),
      ((7:𝓞 K) ∈ w.asIdeal ↔ (7:𝓞 K) ∈ v.asIdeal) ∧
      ∀ x : K, v.valuation K (σ x) = w.valuation K x := by
  let f := RingOfIntegers.mapRingEquiv σ
  let w := HeightOneSpectrum.comap f.toRingHom f.surjective v
  have hw : w.asIdeal.map f = v.asIdeal :=
    Ideal.map_comap_eq_self_of_equiv f v.asIdeal
  refine ⟨w,?_,?_⟩
  · change f (7:𝓞 K) ∈ v.asIdeal ↔ _
    rw [map_ofNat]
  have layers (a : 𝓞 K) (m : ℕ) : f a ∈ v.asIdeal^m ↔ a ∈ w.asIdeal^m := by
    rw [← hw,← Ideal.map_pow]
    exact Ideal.apply_mem_of_equiv_iff
  have integral (a : 𝓞 K) : v.intValuation (f a) = w.intValuation a := by
    by_cases ha : a=0
    · simp [ha]
    have nz : f a ≠ 0 := fun e => ha (f.injective (e.trans (map_zero f).symm))
    have le (m : ℕ) := (v.intValuation_le_pow_iff_mem (f a) m).trans
      ((layers a m).trans (w.intValuation_le_pow_iff_mem a m).symm)
    apply le_antisymm
    · rw [w.intValuation_eq_exp_neg_multiplicity ha]
      apply (le _).mpr
      rw [w.intValuation_eq_exp_neg_multiplicity ha]
    · rw [v.intValuation_eq_exp_neg_multiplicity nz]
      apply (le _).mp
      rw [v.intValuation_eq_exp_neg_multiplicity nz]
  have val (a : 𝓞 K) :
      v.valuation K (σ (algebraMap (𝓞 K) K a)) = w.valuation K (algebraMap (𝓞 K) K a) := by
    change v.valuation K (algebraMap (𝓞 K) K (f a)) = _
    rw [v.valuation_of_algebraMap,w.valuation_of_algebraMap,integral]
  intro x
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  rw [map_div₀,map_div₀,map_div₀,val,val]

#print axioms involutive
#print axioms inertia
#print axioms valuation
#print axioms transport
end
end Proofs.Beal.VariableSplitInertiaSeven
