module

public import Proofs.Beal.VariableThreeSum
import all Proofs.Beal.VariableQuotient
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Tactic

/-! # The conjugate quotient with coefficient three

The coefficient divides a+b. At primes over three the linear factor is
therefore congruent to b(ζ−1), which is a unit when p differs from three.
Away from the conductor the remaining valuations are multiples of q.
-/

@[expose] public section
namespace Proofs.Beal.VariableThreeQuotient

open NumberField IsDedekindDomain FractionalIdeal
open VariableQuotient (j jO FI NoInvertedClasses ideal_root principal_count)
open scoped nonZeroDivisors
noncomputable section

variable {p q : ℕ}

section Linear
variable {R : Type*} [CommRing R]

private theorem order_linear [IsDedekindDomain R]
    (hpo : Odd p) (P : HeightOneSpectrum R) (hp : (p:R) ∉ P.asIdeal)
    {a b c z : R} (hz : z^p = 1) (hab : IsCoprime a b)
    (h3 : IsCoprime (a+b*z) 3) (he : a^p+b^p = 3*c^q) :
    (q:ℤ) ∣ WithZero.log (P.intValuation (a+b*z)) := by
  by_cases h : a+b*z ∈ P.asIdeal
  · let : P.asIdeal.IsPrime := P.isPrime
    have hb : b ∉ P.asIdeal := Ideal.IsPrime.notMem_of_isCoprime_of_mem
      (hab.add_mul_left_left z) h
    have ht : (3:R) ∉ P.asIdeal := Ideal.IsPrime.notMem_of_isCoprime_of_mem h3 h
    have hv : P.intValuation z = 1 :=
      (pow_eq_one_iff_of_nonneg zero_le hpo.pos.ne').mp
        (by rw [← map_pow, hz, map_one])
    obtain ⟨r,hr⟩ := VariableQuotient.factor hpo hz a b
    have hunit : P.intValuation (p*(-(b*z))^(p-1)) = 1 := by
      rw [map_mul, HeightOneSpectrum.intValuation_eq_one_iff.mpr hp, map_pow,
        Valuation.map_neg, map_mul, HeightOneSpectrum.intValuation_eq_one_iff.mpr hb, hv]
      simp
    have small := (P.intValuation_lt_one_iff_mem ((a+b*z)*r)).mpr
      (P.asIdeal.mul_mem_right _ h)
    have hval := congrArg P.intValuation (hr.symm.trans he)
    rw [map_mul, P.intValuation.map_add_eq_of_lt_left (small.trans_eq hunit.symm),
      hunit, mul_one, map_mul, HeightOneSpectrum.intValuation_eq_one_iff.mpr ht,
      one_mul, map_pow] at hval
    rw [hval, WithZero.log_pow, nsmul_eq_mul]
    exact dvd_mul_right _ _
  · simp [HeightOneSpectrum.intValuation_eq_one_iff.mpr h]

end Linear

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

omit [IsCMField K] in
theorem linear_ne (hpo : Odd p) {z : K} (hz : IsPrimitiveRoot z p) {a b c : ℤ}
    (he : a^p+b^p= 3*c^q) (hc : c≠0) : (a:K)+b*z ≠ 0 := by
  obtain ⟨r,hr⟩ := VariableQuotient.factor hpo hz.pow_eq_one (a:K) (b:K)
  intro eq
  rw [eq, zero_mul] at hr
  have eqn : (a:K)^p+(b:K)^p=3*(c:K)^q := by exact_mod_cast he
  exact mul_ne_zero (by norm_num : (3:K) ≠ 0)
    (pow_ne_zero q (show (c:K) ≠ 0 by exact_mod_cast hc)) (eqn.symm.trans hr)

variable [hpP : Fact p.Prime]

omit [IsCMField K] [NumberField K] in
theorem linear_coprime (hpo : Odd p) (h3 : p ≠ 3) {z : K} (hz : IsPrimitiveRoot z p)
    {a b c : ℤ} (hab : IsCoprime a b) (he : a^p+b^p = 3*c^q) :
    IsCoprime ((a:𝓞 K)+b*hz.toInteger) 3 := by
  have hsum := VariableThreeSum.three_dvd hpo he
  have hb : IsCoprime (b:𝓞 K) 3 := by
    have ha : IsCoprime (a+b) b := by simpa using hab.add_mul_left_left 1
    simpa using (ha.symm.of_isCoprime_of_dvd_right hsum).intCast (R:=𝓞 K)
  have hp3 : IsCoprime (p:𝓞 K) 3 := by
    have cp := (Nat.coprime_primes hpP.out (by decide : Nat.Prime 3)).mpr h3
    simpa using cp.isCoprime.intCast (R:=𝓞 K)
  have ht : IsCoprime (hz.toInteger-1) 3 := by
    apply hp3.of_isCoprime_of_dvd_left
    exact (dvd_pow_self _ (Nat.sub_ne_zero_of_lt hpP.out.one_lt)).trans
      (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hz).dvd
  have hs : (3:𝓞 K) ∣ (a:𝓞 K)+b := by simpa using map_dvd (Int.castRingHom (𝓞 K)) hsum
  obtain ⟨w,hw⟩ := hs
  rw [show (a:𝓞 K)+b*hz.toInteger = b*(hz.toInteger-1)+3*w by rw [← hw]; ring]
  exact (hb.mul_left ht).add_mul_left_left _

variable [IsCyclotomicExtension {p} ℚ K]

/-- Every finite valuation of the conjugate quotient is divisible by q. -/
theorem orders (hpo : Odd p) (h3 : p ≠ 3) {z : K} (hz : IsPrimitiveRoot z p) {a b c : ℤ}
    (hab : IsCoprime a b) (he : a^p+b^p= 3*c^q) (hc : c≠0)
    (P : HeightOneSpectrum (𝓞 K)) :
    (q:ℤ) ∣ WithZero.log (P.valuation K (((a:K)+b*z)/((b:K)+a*z))) := by
  by_cases hp : (p : 𝓞 K) ∈ P.asIdeal
  · have fixed := VariableQuotient.fixed_valuation P (VariableQuotient.stable hz P hp) (((a:K)+b*z)/((b:K)+a*z))
    rw [VariableQuotient.conjugate_ratio hz, map_inv₀] at fixed
    have equal := congrArg WithZero.log fixed
    rw [WithZero.log_inv] at equal
    exact (show WithZero.log (P.valuation K (((a:K)+b*z)/((b:K)+a*z))) = 0 by omega) ▸ dvd_zero _
  have step {r s : ℤ} (hrs : IsCoprime r s) (eq : r^p+s^p= 3*c^q) :
      (q:ℤ) ∣ WithZero.log (P.valuation K ((r:K)+s*z)) := by
    have h := order_linear hpo P hp (z := hz.toInteger) (c := (c:𝓞 K))
      (Subtype.ext hz.pow_eq_one) (hrs.map (Int.castRingHom (𝓞 K)))
      (linear_coprime hpo h3 hz hrs eq) (by simp only [Int.coe_castRingHom]; exact_mod_cast eq)
    rw [← P.valuation_of_algebraMap (K:=K)] at h
    simp only [Int.coe_castRingHom, map_add, map_mul, map_intCast] at h
    exact h
  have swap := (add_comm (b^p) (a^p)).trans he
  rw [map_div₀, WithZero.log_div ((P.valuation K).ne_zero_iff.mpr (linear_ne hpo hz he hc))
    ((P.valuation K).ne_zero_iff.mpr (linear_ne hpo hz swap hc))]
  exact dvd_sub (step hab he) (step hab.symm swap)

/-- The q-th root is inverted as a fractional ideal, so its class
belongs to the minus part of the q-torsion. -/
theorem quotient_ideal (hpo : Odd p) (h3 : p ≠ 3) (hq : q ≠ 0) {z : K} (hz : IsPrimitiveRoot z p) {a b c : ℤ}
    (hab : IsCoprime a b) (he : a^p+b^p= 3*c^q) (hc : c≠0) :
    ∃ I : (FI K)ˣ,
      (I : FI K)^q = spanSingleton (𝓞 K)⁰ (((a:K)+b*z)/((b:K)+a*z)) ∧
      (ClassGroup.mk K I)^q = 1 ∧
      FractionalIdeal.ringEquivOfRingEquiv K K (jO K) (I:FI K) = (I:FI K)⁻¹ := by
  let x := ((a:K)+b*z)/((b:K)+a*z)
  have hx : x ≠ 0 := div_ne_zero (linear_ne hpo hz he hc)
    (linear_ne hpo hz ((add_comm _ _).trans he) hc)
  have nz := spanSingleton_ne_zero_iff (S:=(𝓞 K)⁰) |>.mpr hx
  obtain ⟨I,hI,_⟩ := ideal_root hq nz (fun P => by
    rw [principal_count P hx]
    exact dvd_neg.mpr (orders hpo h3 hz hab he hc P))
  have hi : I ≠ 0 := by rintro rfl; simp [hq] at hI; exact nz hI.symm
  refine ⟨Units.mk0 I hi, hI, ?_, ?_⟩
  · rw [← map_pow, ClassGroup.mk_eq_one_iff]
    exact (FractionalIdeal.isPrincipal_iff _).mpr ⟨x,hI⟩
  · let σ := FractionalIdeal.ringEquivOfRingEquiv K K (jO K)
    have hprod : (I * σ I)^q = 1 := by
      rw [mul_pow, ← map_pow, hI]
      dsimp only [σ]
      rw [FractionalIdeal.ringEquivOfRingEquiv_spanSingleton, VariableQuotient.induced_on_field,
        show j K x = x⁻¹ from VariableQuotient.conjugate_ratio hz a b, ← map_mul, mul_inv_cancel₀ hx, map_one]
    obtain ⟨_,_,unique⟩ := ideal_root hq (I:=(1:FI K)) one_ne_zero
      (by intro P; simp [count_one])
    apply eq_inv_of_mul_eq_one_right
    exact (unique _ hprod).trans (unique 1 (one_pow q)).symm

/-- The quotient is a q-th power for every odd q prime to p under
the minus-class test. -/
theorem quotient_power (hpo : Odd p) (h3 : p ≠ 3) (hqo : Odd q) (cop : q.Coprime p)
    {z : K} (hz : IsPrimitiveRoot z p)
    (classes : NoInvertedClasses q K) {a b c : ℤ}
    (hab : IsCoprime a b) (he : a^p+b^p= 3*c^q) (hc : c≠0) :
    ∃ y : K, ((a:K)+b*z)/((b:K)+a*z) = y^q := by
  let x := ((a:K)+b*z)/((b:K)+a*z)
  have hx : x ≠ 0 := div_ne_zero (linear_ne hpo hz he hc)
    (linear_ne hpo hz ((add_comm _ _).trans he) hc)
  obtain ⟨I,hI,hk,hinv⟩ := quotient_ideal hpo h3 hqo.pos.ne' hz hab he hc
  have hclass := classes I hk hinv
  rw [ClassGroup.mk_eq_one_iff, FractionalIdeal.isPrincipal_iff] at hclass
  obtain ⟨w,hw⟩ := hclass
  rw [hw, ← map_pow] at hI
  obtain ⟨e,he'⟩ := spanSingleton_eq_spanSingleton.mp hI
  have form : x = (e:K)*w^q := he'.symm
  obtain ⟨v,hv⟩ := VariableQuotient.unit_ratio hpo (hqo.coprime_two_right.mul_right cop) e
  let r := v * (w / j K w)
  have hr : r^q = x^2 := by
    calc
      _ = x / j K x := by
        rw [form, map_mul, map_pow, mul_div_mul_comm, hv]
        simp only [r, mul_pow, div_pow]
      _ = x^2 := by rw [show j K x = x⁻¹ from VariableQuotient.conjugate_ratio hz a b, div_inv_eq_mul, sq]
  exact VariableQuotient.extract hqo.coprime_two_right hx hr.symm


#print axioms linear_ne
#print axioms linear_coprime
#print axioms orders
#print axioms quotient_ideal
#print axioms quotient_power

end
end Proofs.Beal.VariableThreeQuotient
