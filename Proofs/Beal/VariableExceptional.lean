module

public import Proofs.Beal.VariableGoodPrime
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Tactic

/-! # Character orders at the conductor and the dyadic primes

Any automorphism of the cyclotomic field of conductor p q fixing the
q-th roots of unity acts trivially on the residue field at p. Away
from p, each of the three scales gives a q-th power valuation of 2β.
This includes every prime above two, regardless of its decomposition.
-/

@[expose] public section
namespace Proofs.Beal.VariableExceptional

open NumberField IsDedekindDomain
noncomputable section

variable {p q : ℕ} {E : Type*} [Field E] [NumberField E]

section Conductor
variable [hp : Fact p.Prime] [NeZero q] [IsCyclotomicExtension {p*q} ℚ E]
    (j : E ≃+* E) {ξ : E} (hξ : IsPrimitiveRoot ξ q) (fix : j ξ = ξ)
local notation "O" => 𝓞 E
local notation "jO" => RingOfIntegers.mapRingEquiv j

include hξ fix

theorem exceptional_ideal (v : HeightOneSpectrum O) (hv : (p:O) ∈ v.asIdeal) :
    v.asIdeal.map jO = v.asIdeal := by
  let R := O ⧸ v.asIdeal
  let red : O →+* R := Ideal.Quotient.mk v.asIdeal
  let : v.asIdeal.IsPrime := v.isPrime
  let : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    change (p:R) = 0
    rw [← map_natCast red p]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hv)
  let z := IsCyclotomicExtension.zeta (p*q) ℚ E
  have hz : IsPrimitiveRoot z (p*q) := IsCyclotomicExtension.zeta_spec _ _ _
  obtain ⟨i,_,hi⟩ := hξ.eq_pow_of_pow_eq_one (show (z^p)^q = 1 by rw [← pow_mul, hz.pow_eq_one])
  have fixed : jO (hz.toInteger^p) = hz.toInteger^p := by
    apply Subtype.ext
    change j (z^p) = z^p
    rw [← hi, map_pow, fix]
  have same : red.comp (jO).toRingHom = red := by
    have gen : red (jO hz.toInteger) = red hz.toInteger := by
      apply frobenius_inj R p
      change (red (jO hz.toInteger))^p = (red hz.toInteger)^p
      rw [← map_pow, ← map_pow, ← map_pow, fixed]
    have h := hz.integralPowerBasis.algHom_ext
      (f := (red.comp (jO).toRingHom).toIntAlgHom) (g := red.toIntAlgHom)
      (by simpa using gen)
    exact congrArg AlgHom.toRingHom h
  ext y
  obtain ⟨x,rfl⟩ := (jO).surjective y
  rw [Ideal.apply_mem_of_equiv_iff, ← Ideal.Quotient.eq_zero_iff_mem,
    ← Ideal.Quotient.eq_zero_iff_mem]
  exact (congrArg (· = (0:R)) (DFunLike.congr_fun same x).symm).to_iff

theorem exceptional_valuation (v : HeightOneSpectrum O) (hv : (p:O) ∈ v.asIdeal) (x : E) :
    v.valuation E (j x) = v.valuation E x := by
  have stable := exceptional_ideal j hξ fix v hv
  have layers (a : O) (m : ℕ) : jO a ∈ v.asIdeal^m ↔ a ∈ v.asIdeal^m := by
    have hm : (v.asIdeal^m).map jO = v.asIdeal^m := by rw [Ideal.map_pow,stable]
    simpa only [hm] using Ideal.apply_mem_of_equiv_iff (I:=v.asIdeal^m) (f:=jO) (x:=a)
  have integral (a : O) : v.intValuation (jO a) = v.intValuation a := by
    by_cases ha : a=0
    · simp [ha]
    have hja : jO a ≠ 0 := fun h => ha ((jO).injective (h.trans (map_zero jO).symm))
    have le (m : ℕ) := (v.intValuation_le_pow_iff_mem (jO a) m).trans
      ((layers a m).trans (v.intValuation_le_pow_iff_mem a m).symm)
    apply le_antisymm
    · rw [v.intValuation_eq_exp_neg_multiplicity ha]
      apply (le _).mpr
      rw [v.intValuation_eq_exp_neg_multiplicity ha]
    · rw [v.intValuation_eq_exp_neg_multiplicity hja]
      apply (le _).mp
      rw [v.intValuation_eq_exp_neg_multiplicity hja]
  have val (a : O) : v.valuation E (j (algebraMap O E a)) = v.valuation E (algebraMap O E a) := by
    change v.valuation E (algebraMap O E (jO a)) = _
    simpa only [v.valuation_of_algebraMap] using integral a
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective O x
  rw [map_div₀,map_div₀,map_div₀,val,val]

theorem exceptional_order {x : E} (inverted : j x = x⁻¹)
    (v : HeightOneSpectrum O) (hv : (p:O) ∈ v.asIdeal) :
    WithZero.log (v.valuation E x) = 0 := by
  have equal := congrArg WithZero.log (exceptional_valuation j hξ fix v hv x)
  rw [inverted, map_inv₀, WithZero.log_inv] at equal
  omega

end Conductor

variable [hp : Fact p.Prime]

private theorem cyclotomic_difference {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) {z : K} (hz : IsPrimitiveRoot z p) (hu : V p=1) :
    V z=1 ∧ V (1-z)=1 := by
  have hv : V z=1 := (pow_eq_one_iff_of_nonneg zero_le hp.out.ne_zero).mp
    (by rw [←map_pow,hz.pow_eq_one,map_one])
  refine ⟨hv,le_antisymm (V.map_sub_le (by simp) hv.le) ?_⟩
  have sum : (p:K) = ∑ i ∈ Finset.range p,
      (1-z)*(∑ j ∈ Finset.range i, z^j) := by
    simp_rw [mul_neg_geom_sum]
    rw [Finset.sum_sub_distrib,hz.geom_sum_eq_zero hp.out.one_lt,sub_zero]
    simp
  rw [←hu,sum]
  apply V.map_sum_le
  intro i _
  rw [map_mul]
  apply mul_le_of_le_one_right zero_le
  exact V.map_sum_le (fun j _ => by simp [hv])

/-- The scale exponent on each of the three branches may be arbitrary. -/
def Scale (p q : ℕ) (w s : E) : Prop :=
  (∃ n : ℕ, s = (2-(w+w⁻¹))^n/2) ∨
  (∃ n : ℕ, s = (p:E)^n/2) ∨
  (∃ n : ℕ, s = (2:E)^(q-1)*(p:E)^n)

variable [NeZero q]

theorem good_beta {β s w : E} (odd : Odd p) (hw : IsPrimitiveRoot w p)
    (hs : Scale p q w s) (hβ : β = s * ((1+w)/(1-w)))
    (v : HeightOneSpectrum (𝓞 E)) (hu : v.valuation E (p:E) = 1) :
    ∃ γ, v.valuation E (2*β) = γ^q := by
  let V := v.valuation E
  change V (p:E) = 1 at hu
  obtain ⟨hv,hm⟩ := cyclotomic_difference V hw hu
  have plus := (cyclotomic_difference V (hw.pow_of_coprime 2 odd.coprime_two_left) hu).2
  rw [show 1-w^2=(1-w)*(1+w) by ring, map_mul, hm, one_mul] at plus
  have hw0 := hw.ne_zero hp.out.ne_zero
  have hd : V (2-(w+w⁻¹)) = 1 := by
    rw [show 2-(w+w⁻¹) = -(1-w)^2/w by field_simp; ring]
    simp [hv,hm]
  change ∃ γ, V (2*β) = γ^q
  rw [hβ, ← mul_assoc, map_mul, map_div₀, plus, hm, one_div, inv_one, mul_one]
  rcases hs with ⟨n,rfl⟩ | ⟨n,rfl⟩ | ⟨n,rfl⟩
  · exact ⟨1, by rw [mul_div_cancel₀ _ two_ne_zero, map_pow, hd, one_pow, one_pow]⟩
  · exact ⟨1, by rw [mul_div_cancel₀ _ two_ne_zero, map_pow, hu, one_pow, one_pow]⟩
  · exact ⟨V 2, by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (NeZero.pos q),
                      map_mul, map_pow, map_pow, hu, one_pow, mul_one]⟩

variable [IsCyclotomicExtension {p*q} ℚ E]

theorem orders (j : E ≃+* E) {ξ β s w : E} (hξ : IsPrimitiveRoot ξ q) (fix : j ξ = ξ)
    (odd : Odd p) (hw : IsPrimitiveRoot w p) (hs : Scale p q w s)
    (hβ : β = s * ((1+w)/(1-w))) (x : Eˣ) (inverted : j (x:E) = (x:E)⁻¹)
    (good : ∀ v : HeightOneSpectrum (𝓞 E), (∃ γ, v.valuation E (2*β) = γ^q) →
      (q:ℤ) ∣ WithZero.log (v.valuation E (x:E))) (v : HeightOneSpectrum (𝓞 E)) :
    (q:ℤ) ∣ WithZero.log (v.valuation E (x:E)) := by
  by_cases bad : (p : 𝓞 E) ∈ v.asIdeal
  · rw [exceptional_order j hξ fix inverted v bad]
    exact dvd_zero _
  · exact good v (good_beta odd hw hs hβ v
      (by simpa only [map_natCast] using (v.valuation_eq_one_iff_notMem (K:=E)).mpr bad))

#print axioms exceptional_ideal
#print axioms exceptional_order
#print axioms good_beta
#print axioms orders

end
end Proofs.Beal.VariableExceptional
