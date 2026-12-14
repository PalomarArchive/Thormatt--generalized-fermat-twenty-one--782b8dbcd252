module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Tactic

/-! # The conjugate quotient for the signature (41, 41, 7)

The quotient has a seventh-power fractional ideal even when 41 divides the
sum of the bases. At 41 the two valuations agree by conjugation. Away from
41 the complementary factor is a unit at each prime of the linear factor.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneQuotient

open NumberField IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors
noncomputable section

private theorem coprime_inputs {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^41 + b^41 = c^7) : IsCoprime a b := by
  have hd : (Int.gcd a b : ℤ) ∣ c^7 := by
    rw [← he]
    exact dvd_add ((Int.gcd_dvd_left a b).trans (dvd_pow_self _ (by decide : 41 ≠ 0)))
      ((Int.gcd_dvd_right a b).trans (dvd_pow_self _ (by decide : 41 ≠ 0)))
  have hu := (Int.isCoprime_iff_gcd_eq_one.mpr hg).pow_right.isUnit_of_dvd hd
  exact Int.isCoprime_iff_gcd_eq_one.mpr
    (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp
      (show (Int.gcd a b : ℤ) ∣ ((1 : ℕ) : ℤ) from isUnit_iff_dvd_one.mp hu)))

section Linear
variable {R : Type*} [CommRing R]

private theorem expansion (x t : R) (n : ℕ) :
    ∃ r, (x+t)^(n+1) = x^(n+1) + t * (((n+1 : ℕ) : R) * x^n + t*r) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨((n+1 : ℕ) : R) * x^n + (x+t)*r, ?_⟩
    rw [pow_succ (x+t), hr]
    push_cast
    ring

private theorem factor {z : R} (hz : z^41 = 1) (a b : R) :
    ∃ r, a^41+b^41 = (a+b*z) * (41*(-(b*z))^40 + (a+b*z)*r) := by
  obtain ⟨r,hr⟩ := expansion (-(b*z)) (a+b*z) 40
  rw [show -(b*z)+(a+b*z) = a by ring, show 40+1=41 by decide,
    (by decide : Odd 41).neg_pow, mul_pow b z, hz, mul_one] at hr
  norm_num only [Nat.cast_ofNat] at hr
  exact ⟨r, by linear_combination hr⟩

private theorem order_linear [IsDedekindDomain R]
    (P : HeightOneSpectrum R) (hp : (41:R) ∉ P.asIdeal)
    {a b c z : R} (hz : z^41 = 1) (hab : IsCoprime a b)
    (he : a^41+b^41 = c^7) :
    (7:ℤ) ∣ WithZero.log (P.intValuation (a+b*z)) := by
  by_cases h : a+b*z ∈ P.asIdeal
  · let : P.asIdeal.IsPrime := P.isPrime
    have hb : b ∉ P.asIdeal := Ideal.IsPrime.notMem_of_isCoprime_of_mem
      (hab.add_mul_left_left z) h
    have hv : P.intValuation z = 1 :=
      (pow_eq_one_iff_of_nonneg zero_le (by decide : 41 ≠ 0)).mp
        (by rw [← map_pow, hz, map_one])
    obtain ⟨r,hr⟩ := factor hz a b
    have hunit : P.intValuation (41*(-(b*z))^40) = 1 := by
      rw [map_mul, HeightOneSpectrum.intValuation_eq_one_iff.mpr hp, map_pow,
        Valuation.map_neg, map_mul, HeightOneSpectrum.intValuation_eq_one_iff.mpr hb, hv]
      simp
    have small := (P.intValuation_lt_one_iff_mem ((a+b*z)*r)).mpr
      (P.asIdeal.mul_mem_right _ h)
    have hval := congrArg P.intValuation (hr.symm.trans he)
    rw [map_mul, P.intValuation.map_add_eq_of_lt_left (small.trans_eq hunit.symm),
      hunit, mul_one, map_pow] at hval
    rw [hval, WithZero.log_pow, nsmul_eq_mul]
    exact dvd_mul_right _ _
  · simp [HeightOneSpectrum.intValuation_eq_one_iff.mpr h]

end Linear

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {41} ℚ K]

local instance cm : IsCMField K :=
  IsCyclotomicExtension.Rat.isCMField K (S := {41}) ⟨41, rfl, by decide⟩

abbrev j (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {41} ℚ K] :=
  IsCMField.complexConj K

abbrev jO (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {41} ℚ K] :=
  RingOfIntegers.mapRingEquiv (j K).toRingEquiv

private theorem conjugate {z : K} (hz : IsPrimitiveRoot z 41) : j K z = z⁻¹ := by
  let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  apply φ.injective
  rw [map_inv₀, IsCMField.complexEmbedding_complexConj]
  apply (Complex.inv_eq_conj _).symm
  exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,hz.pow_eq_one,map_one])
    (by decide : 41 ≠ 0)

omit [IsCyclotomicExtension {41} ℚ K] in
private theorem linear_ne {z : K} (hz : IsPrimitiveRoot z 41) {a b c : ℤ}
    (he : a^41+b^41=c^7) (hc : c≠0) : (a:K)+b*z ≠ 0 := by
  obtain ⟨r,hr⟩ := factor hz.pow_eq_one (a:K) (b:K)
  intro eq
  rw [eq, zero_mul] at hr
  have eqn : (a:K)^41+(b:K)^41=(c:K)^7 := by exact_mod_cast he
  exact pow_ne_zero 7 (show (c:K) ≠ 0 by exact_mod_cast hc) (eqn.symm.trans hr)

private theorem conjugate_ratio {z : K} (hz : IsPrimitiveRoot z 41) (a b : ℤ) :
    j K (((a:K)+b*z)/((b:K)+a*z)) = (((a:K)+b*z)/((b:K)+a*z))⁻¹ := by
  rw [map_div₀, map_add, map_add, map_mul, map_mul, map_intCast, map_intCast, conjugate hz, inv_div]
  have nz := hz.ne_zero (by decide)
  rw [show (a:K)+b*z⁻¹ = ((b:K)+a*z)/z by field_simp; ring,
      show (b:K)+a*z⁻¹ = ((a:K)+b*z)/z by field_simp; ring,
      div_div_div_cancel_right₀ nz]

private theorem stable {z : K} (hz : IsPrimitiveRoot z 41)
    (P : HeightOneSpectrum (𝓞 K)) (hp : (41 : 𝓞 K) ∈ P.asIdeal) :
    P.asIdeal.map (jO K) = P.asIdeal := by
  let R := (𝓞 K) ⧸ P.asIdeal
  let red : (𝓞 K) →+* R := Ideal.Quotient.mk P.asIdeal
  let : P.asIdeal.IsPrime := P.isPrime
  let : Fact (Nat.Prime 41) := ⟨by decide⟩
  let : CharP R 41 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 41)).mpr
    (by change (41:R) = 0; rw [← map_ofNat red 41]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  have unity (x : 𝓞 K) (h : x^41 = 1) : red x = 1 := by
    apply frobenius_inj R 41
    change (red x)^41 = (1:R)^41
    rw [← map_pow, h, map_one, one_pow]
  have hz' : hz.toInteger^41 = 1 := Subtype.ext hz.pow_eq_one
  have same : red.comp (jO K).toRingHom = red := by
    have gen : red (jO K hz.toInteger) = red hz.toInteger := by
      rw [unity _ hz', unity _ (by rw [← map_pow, hz', map_one])]
    have h := hz.integralPowerBasis.algHom_ext
      (f := (red.comp (jO K).toRingHom).toIntAlgHom) (g := red.toIntAlgHom)
      (by simpa using gen)
    exact congrArg AlgHom.toRingHom h
  ext y
  obtain ⟨x, rfl⟩ := (jO K).surjective y
  rw [Ideal.apply_mem_of_equiv_iff, ← Ideal.Quotient.eq_zero_iff_mem,
    ← Ideal.Quotient.eq_zero_iff_mem]
  exact (congrArg (· = (0:R)) (DFunLike.congr_fun same x).symm).to_iff

private theorem fixed_valuation (P : HeightOneSpectrum (𝓞 K))
    (hs : P.asIdeal.map (jO K) = P.asIdeal) (x : K) :
    P.valuation K (j K x) = P.valuation K x := by
  have layers (a : 𝓞 K) (m : ℕ) : jO K a ∈ P.asIdeal^m ↔ a ∈ P.asIdeal^m := by
    have hm : (P.asIdeal^m).map (jO K) = P.asIdeal^m := by rw [Ideal.map_pow, hs]
    simpa only [hm] using Ideal.apply_mem_of_equiv_iff (I:=P.asIdeal^m) (f:=jO K) (x:=a)
  have integral (a : 𝓞 K) : P.intValuation (jO K a) = P.intValuation a := by
    by_cases ha : a = 0
    · simp [ha]
    have hja : jO K a ≠ 0 := fun h => ha ((jO K).injective (h.trans (map_zero _).symm))
    have le (m : ℕ) := (P.intValuation_le_pow_iff_mem (jO K a) m).trans
      ((layers a m).trans (P.intValuation_le_pow_iff_mem a m).symm)
    apply le_antisymm
    · rw [P.intValuation_eq_exp_neg_multiplicity ha]
      apply (le _).mpr
      rw [P.intValuation_eq_exp_neg_multiplicity ha]
    · rw [P.intValuation_eq_exp_neg_multiplicity hja]
      apply (le _).mp
      rw [P.intValuation_eq_exp_neg_multiplicity hja]
  have val (a : 𝓞 K) : P.valuation K (j K (algebraMap (𝓞 K) K a)) =
      P.valuation K (algebraMap (𝓞 K) K a) := by
    change P.valuation K (algebraMap (𝓞 K) K (jO K a)) = _
    simpa only [P.valuation_of_algebraMap] using integral a
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  rw [map_div₀, map_div₀, map_div₀, val, val]

/-- Every finite valuation of the conjugate quotient is divisible by seven. -/
theorem orders {z : K} (hz : IsPrimitiveRoot z 41) {a b c : ℤ}
    (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^41+b^41=c^7) (hc : c≠0)
    (P : HeightOneSpectrum (𝓞 K)) :
    (7:ℤ) ∣ WithZero.log (P.valuation K (((a:K)+b*z)/((b:K)+a*z))) := by
  by_cases hp : (41 : 𝓞 K) ∈ P.asIdeal
  · have fixed := fixed_valuation P (stable hz P hp) (((a:K)+b*z)/((b:K)+a*z))
    rw [conjugate_ratio hz, map_inv₀] at fixed
    have equal := congrArg WithZero.log fixed
    rw [WithZero.log_inv] at equal
    omega
  have step {r s : ℤ} (hrs : IsCoprime r s) (eq : r^41+s^41=c^7) :
      (7:ℤ) ∣ WithZero.log (P.valuation K ((r:K)+s*z)) := by
    have h := order_linear P hp (z := hz.toInteger) (c := (c:𝓞 K))
      (Subtype.ext hz.pow_eq_one) (hrs.map (Int.castRingHom (𝓞 K)))
      (by simp only [Int.coe_castRingHom]; exact_mod_cast eq)
    rw [← P.valuation_of_algebraMap (K:=K)] at h
    simp only [Int.coe_castRingHom, map_add, map_mul, map_intCast] at h
    exact h
  have hab := coprime_inputs hg he
  have swap := (add_comm (b^41) (a^41)).trans he
  rw [map_div₀, WithZero.log_div ((P.valuation K).ne_zero_iff.mpr (linear_ne hz he hc))
    ((P.valuation K).ne_zero_iff.mpr (linear_ne hz swap hc))]
  exact dvd_sub (step hab he) (step hab.symm swap)

/- The fractional-ideal argument is the one from SeventeenDescentIdeal,
   here with an arbitrary exponent and field for the factorization step. -/
abbrev FI (K : Type*) [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K

omit [IsCyclotomicExtension {41} ℚ K] in
private theorem principal_count (P : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    count K P (spanSingleton (𝓞 K)⁰ x) = -WithZero.log (P.valuation K x) := by
  have integral {a : 𝓞 K} (ha : a ≠ 0) :
      count K P (spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a)) =
        -WithZero.log (P.valuation K (algebraMap (𝓞 K) K a)) := by
    rw [← coeIdeal_span_singleton, count_coeIdeal K P (by simpa using ha),
      P.valuation_of_algebraMap, P.intValuation_if_neg ha, WithZero.log_exp, neg_neg]
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hne := div_ne_zero_iff.mp hx
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha : a ≠ 0 := fun h => hne.1 (h ▸ map_zero _)
  rw [map_div₀, map_div₀, WithZero.log_div ((P.valuation K).ne_zero_iff.mpr hne.1)
    ((P.valuation K).ne_zero_iff.mpr hne.2), div_eq_mul_inv, count_mul K P
    (spanSingleton_ne_zero_iff.mpr hne.1) (inv_ne_zero (spanSingleton_ne_zero_iff.mpr hne.2)),
    count_inv, integral ha, integral hb']
  abel

omit [IsCyclotomicExtension {41} ℚ K] in
private theorem ideal_root {n : ℕ} (hn : n ≠ 0) {I : FI K} (hI : I ≠ 0)
    (h : ∀ P : HeightOneSpectrum (𝓞 K), (n:ℤ) ∣ count K P I) :
    ∃! J : FI K, J^n = I := by
  classical
  let e (P : HeightOneSpectrum (𝓞 K)) := count K P I / n
  let f (P : HeightOneSpectrum (𝓞 K)) := (P.asIdeal : FI K)^e P
  have finite : (Function.mulSupport f).Finite := by
    have hh := Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors I)
    apply hh.subset
    intro P hp hc
    exact hp (by simp [f,e,hc])
  refine ⟨∏ᶠ P, f P, ?_, ?_⟩
  · change (∏ᶠ P, f P)^n = I
    rw [finprod_pow finite, ← finprod_heightOneSpectrum_factorization' K hI]
    apply finprod_congr
    intro P
    change ((P.asIdeal : FI K)^e P)^n = _
    rw [← zpow_natCast, ← zpow_mul]
    exact congrArg _ (Int.ediv_mul_cancel (h P))
  · intro J hJ
    have hJ0 : J ≠ 0 := by rintro rfl; simp [hn] at hJ; exact hI hJ.symm
    rw [← finprod_heightOneSpectrum_factorization' K hJ0]
    apply finprod_congr
    intro P
    have H := congrArg (count K P) hJ
    rw [count_pow] at H
    change (P.asIdeal : FI K)^count K P J = (P.asIdeal : FI K)^(count K P I / n)
    rw [← H, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hn)]

private theorem induced_on_field (x : K) :
    IsFractionRing.ringEquivOfRingEquiv (K:=K) (L:=K) (jO K) x = j K x := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  rw [map_div₀, map_div₀, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

/-- The seventh root is inverted as a fractional ideal, so its class
belongs to the minus part of the seven-torsion. -/
theorem quotient_ideal {z : K} (hz : IsPrimitiveRoot z 41) {a b c : ℤ}
    (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^41+b^41=c^7) (hc : c≠0) :
    ∃ I : (FI K)ˣ,
      (I : FI K)^7 = spanSingleton (𝓞 K)⁰ (((a:K)+b*z)/((b:K)+a*z)) ∧
      (ClassGroup.mk K I)^7 = 1 ∧
      FractionalIdeal.ringEquivOfRingEquiv K K (jO K) (I:FI K) = (I:FI K)⁻¹ := by
  let x := ((a:K)+b*z)/((b:K)+a*z)
  have hx : x ≠ 0 := div_ne_zero (linear_ne hz he hc)
    (linear_ne hz ((add_comm _ _).trans he) hc)
  have nz := spanSingleton_ne_zero_iff (S:=(𝓞 K)⁰) |>.mpr hx
  obtain ⟨I,hI,_⟩ := ideal_root (by decide : 7 ≠ 0) nz (fun P => by
    rw [principal_count P hx]
    exact dvd_neg.mpr (orders hz hg he hc P))
  have hi : I ≠ 0 := by rintro rfl; simp at hI; exact nz hI.symm
  refine ⟨Units.mk0 I hi, hI, ?_, ?_⟩
  · rw [← map_pow, ClassGroup.mk_eq_one_iff]
    exact (FractionalIdeal.isPrincipal_iff _).mpr ⟨x,hI⟩
  · let σ := FractionalIdeal.ringEquivOfRingEquiv K K (jO K)
    have hprod : (I * σ I)^7 = 1 := by
      rw [mul_pow, ← map_pow, hI]
      dsimp only [σ]
      rw [FractionalIdeal.ringEquivOfRingEquiv_spanSingleton, induced_on_field,
        show j K x = x⁻¹ from conjugate_ratio hz a b, ← map_mul, mul_inv_cancel₀ hx, map_one]
    obtain ⟨_,_,unique⟩ := ideal_root (by decide : 7 ≠ 0) (I:=(1:FI K)) one_ne_zero
      (by intro P; simp [count_one])
    apply eq_inv_of_mul_eq_one_right
    exact (unique _ hprod).trans (unique 1 (one_pow 7)).symm

/-- The class-group hypothesis used in the descent. It is enough to test
classes of ideals inverted by complex conjugation. -/
def NoInvertedSevenClasses (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {41} ℚ K] : Prop :=
  ∀ I : (FI K)ˣ, (ClassGroup.mk K I)^7 = 1 →
    FractionalIdeal.ringEquivOfRingEquiv K K (jO K) (I:FI K) = (I:FI K)⁻¹ →
    ClassGroup.mk K I = 1

private theorem unit_ratio (e : (𝓞 K)ˣ) :
    ∃ v : K, (e:𝓞 K)/j K (e:𝓞 K) = v^7 := by
  let τ := IsCMField.unitsMulComplexConjInv K e
  have ht : τ^82 = 1 := by
    have h := pow_card_eq_one' (x := τ)
    have ho : Units.torsionOrder K = 82 := by
      rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 41)]
      decide
    change Nat.card (Units.torsion K) = 82 at ho
    simpa only [ho] using h
  let f : Units.torsion K →* K :=
    ((algebraMap (𝓞 K) K).toMonoidHom.comp (Units.coeHom (𝓞 K))).comp (Units.torsion K).subtype
  have hτ : f τ = (e:𝓞 K)/j K (e:𝓞 K) := by
    change ((e * (IsCMField.unitsComplexConj K e)⁻¹ : (𝓞 K)ˣ) : K) = _
    rw [Units.val_mul, map_mul]
    rw [div_eq_mul_inv]
    congr 1
    exact map_units_inv (algebraMap (𝓞 K) K) (IsCMField.unitsComplexConj K e)
  refine ⟨(f τ)^47, ?_⟩
  rw [← hτ, ← pow_mul, show 47*7=82*4+1 by decide, pow_succ, pow_mul, ← map_pow, ht,
    map_one, one_pow, one_mul]

/-- Under the indicated minus-class hypothesis, the conjugate quotient
itself is a seventh power in the field of conductor 41. -/
theorem quotient_seventh {z : K} (hz : IsPrimitiveRoot z 41)
    (classes : NoInvertedSevenClasses K) {a b c : ℤ}
    (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^41+b^41=c^7) (hc : c≠0) :
    ∃ y : K, ((a:K)+b*z)/((b:K)+a*z) = y^7 := by
  let x := ((a:K)+b*z)/((b:K)+a*z)
  have hx : x ≠ 0 := div_ne_zero (linear_ne hz he hc)
    (linear_ne hz ((add_comm _ _).trans he) hc)
  obtain ⟨I,hI,hk,hinv⟩ := quotient_ideal hz hg he hc
  have hclass := classes I hk hinv
  rw [ClassGroup.mk_eq_one_iff, FractionalIdeal.isPrincipal_iff] at hclass
  obtain ⟨w,hw⟩ := hclass
  rw [hw, ← map_pow] at hI
  obtain ⟨e,he'⟩ := spanSingleton_eq_spanSingleton.mp hI
  have form : x = (e:K)*w^7 := he'.symm
  obtain ⟨v,hv⟩ := unit_ratio e
  let r := v * (w / j K w)
  have hr : r^7 = x^2 := by
    calc
      _ = x / j K x := by
        rw [form, map_mul, map_pow, mul_div_mul_comm, hv]
        simp only [r, mul_pow, div_pow]
      _ = x^2 := by rw [show j K x = x⁻¹ from conjugate_ratio hz a b, div_inv_eq_mul, sq]
  refine ⟨r^4/x, ?_⟩
  change x = _
  rw [div_pow, ← pow_mul, show 4*7=7*4 by decide, pow_mul, hr]
  field_simp

#print axioms orders
#print axioms quotient_ideal
#print axioms quotient_seventh

end
end Proofs.Beal.FortyOneQuotient
