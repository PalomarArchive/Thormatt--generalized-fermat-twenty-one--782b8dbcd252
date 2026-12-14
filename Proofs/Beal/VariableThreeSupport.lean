module

public import Proofs.Beal.VariableExceptional
public import Proofs.Beal.VariableAwayFields
import Mathlib.Tactic

/-! # Adding a prime whose decomposition group contains j

The simultaneous automorphism acting by inversion on ζₚ and fixing ζ_q
agrees with an iterate of Frobenius at primes above ℓ whenever ℓ^n
represents its exponent. This forces the order of every inverted element
to vanish there. For ℓ=3 and conductor 119 take n=24.
-/

@[expose] public section
namespace Proofs.Beal.VariableThreeSupport
open NumberField IsDedekindDomain VariableAwayFields
noncomputable section
set_option maxHeartbeats 1100000

variable {p q ℓ : ℕ} [Fact p.Prime] [Fact q.Prime]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable (h : Range p q)
local notation "O" => 𝓞 E
local notation "jO" => RingOfIntegers.mapRingEquiv (j E h)

def AtPrime (h : Range p q) (ℓ : ℕ) : Prop :=
  ∃ n : ℕ, (ℓ^n) % (p*q) = (residue h).val

scoped instance : Fact (Nat.Prime 17) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem three : AtPrime (p:=17) (q:=7) (by constructor <;> decide) 3 := by
  exact ⟨24,by decide +kernel⟩

variable [hl : Fact ℓ.Prime] (condition : AtPrime h ℓ)
include condition

theorem stable (v : HeightOneSpectrum O) (hv : (ℓ:O) ∈ v.asIdeal) :
    v.asIdeal.map jO = v.asIdeal := by
  obtain ⟨n,hn⟩ := condition
  let R := O ⧸ v.asIdeal
  let red : O →+* R := Ideal.Quotient.mk v.asIdeal
  let : v.asIdeal.IsPrime := v.isPrime
  let : CharP R ℓ := (CharP.charP_iff_prime_eq_zero hl.out).mpr (by
    change (ℓ:R) = 0
    rw [← map_natCast red ℓ]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hv)
  let z := IsCyclotomicExtension.zeta (p*q) ℚ E
  have hz : IsPrimitiveRoot z (p*q) := IsCyclotomicExtension.zeta_spec _ _ _
  have same : red.comp (jO).toRingHom = (iterateFrobenius R ℓ n).comp red := by
    have gen : red (jO hz.toInteger) = (red hz.toInteger)^(ℓ^n) := by
      have he : jO hz.toInteger = hz.toInteger^(ℓ^n) := by
        apply Subtype.ext
        change j E h z = z^(ℓ^n)
        rw [j_pow E h hz.pow_eq_one,←pow_mod_orderOf z (ℓ^n),←hz.eq_orderOf,hn]
      rw [he,map_pow]
    have hh := hz.integralPowerBasis.algHom_ext
      (f := (red.comp (jO).toRingHom).toIntAlgHom)
      (g := ((iterateFrobenius R ℓ n).comp red).toIntAlgHom) (by simpa [iterateFrobenius_def] using gen)
    exact congrArg AlgHom.toRingHom hh
  ext y
  obtain ⟨x,rfl⟩ := (jO).surjective y
  rw [Ideal.apply_mem_of_equiv_iff, ← Ideal.Quotient.eq_zero_iff_mem,
    ← Ideal.Quotient.eq_zero_iff_mem]
  have eq : red (jO x) = (red x)^(ℓ^n) := DFunLike.congr_fun same x
  change red x = 0 ↔ red (jO x) = 0
  rw [eq,pow_eq_zero_iff (pow_ne_zero _ hl.out.ne_zero)]

theorem invariant (v : HeightOneSpectrum O) (hv : (ℓ:O) ∈ v.asIdeal) (x : E) :
    v.valuation E (j E h x) = v.valuation E x := by
  have stable := stable E h condition v hv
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
  have val (a : O) : v.valuation E (j E h (algebraMap O E a)) = v.valuation E (algebraMap O E a) := by
    change v.valuation E (algebraMap O E (jO a)) = _
    simpa only [v.valuation_of_algebraMap] using integral a
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective O x
  rw [map_div₀,map_div₀,map_div₀,val,val]


theorem order_zero {x : E} (inverted : j E h x = x⁻¹)
    (v : HeightOneSpectrum O) (hv : (ℓ:O) ∈ v.asIdeal) :
    WithZero.log (v.valuation E x) = 0 := by
  have equal := congrArg WithZero.log (invariant E h condition v hv x)
  rw [inverted, map_inv₀, WithZero.log_inv] at equal
  omega

#print axioms three
#print axioms stable
#print axioms invariant
#print axioms order_zero
end
end Proofs.Beal.VariableThreeSupport
