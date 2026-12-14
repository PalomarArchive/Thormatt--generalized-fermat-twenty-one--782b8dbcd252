module

public import Proofs.Beal.FortyOneFields
public import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Tactic

/-! # Exceptional primes in the conductor-287 field

The involution inverting the 41st root fixes each prime above 2 and
each prime above 41. Its inverted elements have order zero there.
For the three scales of the genus-three descent, every other prime
is a unit place for 2β.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneExceptional

open NumberField IsDedekindDomain
open FortyOneFields (E j)
open FortyOneOrbitUnits (generator_primitive)
noncomputable section
set_option maxRecDepth 4000

abbrev O := 𝓞 E
abbrev jO := FortyOneClassBound.jO E
private abbrev gen : O := generator_primitive.toInteger

private theorem j_gen : jO gen = gen^204 :=
  Subtype.ext (FortyOneClassBound.j_zeta E generator_primitive.pow_eq_one)
private theorem gen_order : gen^287 = 1 := Subtype.ext generator_primitive.pow_eq_one

private theorem ringHom_ext {S : Type*} [CommRing S] {f g : O →+* S}
    (hg : f gen = g gen) : f=g := by
  have h := generator_primitive.integralPowerBasis.algHom_ext (f:=f.toIntAlgHom) (g:=g.toIntAlgHom)
    (by simpa using hg)
  exact congrArg AlgHom.toRingHom h

/-- At 2 the induced residue map is 30th power of Frobenius. -/
theorem reduction_two (p : HeightOneSpectrum O) (h2 : (2:O) ∈ p.asIdeal) (x : O) :
    Ideal.Quotient.mk p.asIdeal (jO x) = (Ideal.Quotient.mk p.asIdeal x)^(2^30) := by
  let R := O ⧸ p.asIdeal
  let red : O →+* R := Ideal.Quotient.mk p.asIdeal
  let : p.asIdeal.IsPrime := p.isPrime
  let : CharP R 2 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr
    (by change (2:R) = 0; rw [← map_ofNat red 2]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h2)
  have hh : red.comp jO.toRingHom = (iterateFrobenius R 2 30).comp red := by
    apply ringHom_ext
    change red (jO gen) = (red gen)^(2^30)
    rw [j_gen,map_pow, show 2^30=287*3741260+204 by decide, pow_add, pow_mul,
      ←map_pow red gen 287, gen_order, map_one, one_pow, one_mul]
  exact DFunLike.congr_fun hh x

/-- At 41 the induced residue map is the identity. -/
theorem reduction_forty_one (p : HeightOneSpectrum O) (h41 : (41:O) ∈ p.asIdeal) (x : O) :
    Ideal.Quotient.mk p.asIdeal (jO x) = Ideal.Quotient.mk p.asIdeal x := by
  let R := O ⧸ p.asIdeal
  let red : O →+* R := Ideal.Quotient.mk p.asIdeal
  let : p.asIdeal.IsPrime := p.isPrime
  let : Fact (Nat.Prime 41) := ⟨by decide⟩
  let : CharP R 41 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 41)).mpr
    (by change (41:R) = 0; rw [← map_ofNat red 41]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h41)
  have hz : (red gen)^7=1 := by
    apply frobenius_inj R 41
    change ((red gen)^7)^41 = (1:R)^41
    rw [←pow_mul,←map_pow,gen_order,map_one,one_pow]
  have hh : red.comp jO.toRingHom = red := by
    apply ringHom_ext
    change red (jO gen)=red gen
    rw [j_gen,map_pow]
    change (red gen)^(7*29+1)=red gen
    rw [pow_add,pow_mul,hz,one_pow,one_mul,pow_one]
  exact DFunLike.congr_fun hh x

/-- Each prime over 2 or 41 is preserved individually. -/
theorem exceptional_ideal (p : HeightOneSpectrum O)
    (hp : (2:O) ∈ p.asIdeal ∨ (41:O) ∈ p.asIdeal) : p.asIdeal.map jO = p.asIdeal := by
  let : p.asIdeal.IsPrime := p.isPrime
  have stays (x : O) : jO x ∈ p.asIdeal ↔ x ∈ p.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.eq_zero_iff_mem]
    rcases hp with h | h
    · rw [reduction_two p h,pow_eq_zero_iff (by decide : 2^30 ≠ 0)]
    · rw [reduction_forty_one p h]
  ext y
  obtain ⟨x,rfl⟩ := jO.surjective y
  exact Ideal.apply_mem_of_equiv_iff.trans (stays x).symm

/-- The normalized valuation in the fraction field is preserved at each
exceptional prime, including on fractions with poles. -/
theorem exceptional_valuation (p : HeightOneSpectrum O)
    (hp : (2:O) ∈ p.asIdeal ∨ (41:O) ∈ p.asIdeal) (x : E) :
    p.valuation E (j x) = p.valuation E x := by
  have stable := exceptional_ideal p hp
  have layers (a : O) (m : ℕ) : jO a ∈ p.asIdeal^m ↔ a ∈ p.asIdeal^m := by
    have hm : (p.asIdeal^m).map jO = p.asIdeal^m := by rw [Ideal.map_pow,stable]
    simpa only [hm] using Ideal.apply_mem_of_equiv_iff (I:=p.asIdeal^m) (f:=jO) (x:=a)
  have integral (a : O) : p.intValuation (jO a) = p.intValuation a := by
    by_cases ha : a=0
    · simp [ha]
    have hja : jO a ≠ 0 := fun h => ha (jO.injective (h.trans (map_zero jO).symm))
    have le (m : ℕ) := (p.intValuation_le_pow_iff_mem (jO a) m).trans
      ((layers a m).trans (p.intValuation_le_pow_iff_mem a m).symm)
    apply le_antisymm
    · rw [p.intValuation_eq_exp_neg_multiplicity ha]
      apply (le _).mpr
      rw [p.intValuation_eq_exp_neg_multiplicity ha]
    · rw [p.intValuation_eq_exp_neg_multiplicity hja]
      apply (le _).mp
      rw [p.intValuation_eq_exp_neg_multiplicity hja]
  have val (a : O) : p.valuation E (j (algebraMap O E a)) = p.valuation E (algebraMap O E a) := by
    change p.valuation E (algebraMap O E (jO a)) = _
    simpa only [p.valuation_of_algebraMap] using integral a
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective O x
  rw [map_div₀,map_div₀,map_div₀,val,val]

private theorem cyclotomic_difference {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) {z : K} (hz : IsPrimitiveRoot z 41) (h41 : V 41=1) :
    V z=1 ∧ V (1-z)=1 := by
  have hv : V z=1 := (pow_eq_one_iff_of_nonneg zero_le (by decide : 41≠0)).mp
    (by rw [←map_pow,hz.pow_eq_one,map_one])
  refine ⟨hv,le_antisymm (V.map_sub_le (by simp) hv.le) ?_⟩
  have sum : (41:K) = ∑ i ∈ Finset.range 41,
      (1-z)*(∑ j ∈ Finset.range i, z^j) := by
    simp_rw [mul_neg_geom_sum]
    rw [Finset.sum_sub_distrib,hz.geom_sum_eq_zero (by decide),sub_zero]
    simp
  rw [←h41,sum]
  apply V.map_sum_le
  intro i _
  rw [map_mul]
  apply mul_le_of_le_one_right zero_le
  exact V.map_sum_le (fun j _ => by simp [hv])

/-- Away from 2 and 41 all three branch constants are valuation units. -/
theorem good_beta {β s w : E} (hw : IsPrimitiveRoot w 41)
    (hs : s = (2-(w+w⁻¹))^4/2 ∨ s = 41^3/2 ∨ s = 64*41^6)
    (hβ : β = s * ((1+w)/(1-w))) (p : HeightOneSpectrum O)
    (h2 : p.valuation E 2 = 1) (h41 : p.valuation E 41 = 1) :
    p.valuation E (2*β) = 1 := by
  let V := p.valuation E
  change V 2 = 1 at h2
  change V 41 = 1 at h41
  obtain ⟨hv,hm⟩ := cyclotomic_difference V hw h41
  have hp := (cyclotomic_difference V (hw.pow_of_coprime 2 (by decide)) h41).2
  rw [show 1-w^2=(1-w)*(1+w) by ring, map_mul, hm, one_mul] at hp
  have hw0 := hw.ne_zero (by decide : 41 ≠ 0)
  have hd : V (2-(w+w⁻¹)) = 1 := by
    rw [show 2-(w+w⁻¹) = -(1-w)^2/w by field_simp; ring]
    simp [hv,hm]
  have h64 : V 64 = 1 := by rw [show (64:E)=2^6 by norm_num, map_pow, h2, one_pow]
  change V (2*β) = 1
  rw [hβ]
  rcases hs with rfl|rfl|rfl <;>
    simp only [map_div₀, map_mul, map_pow, h2, h41, h64, hd, hp, hm, one_div, inv_one,
      one_mul, one_pow]

/-- An inverted element has zero order at every prime over 2 or 41. -/
theorem exceptional_order (x : E) (inverted : j x = x⁻¹) (p : HeightOneSpectrum O)
    (hp : (2:O) ∈ p.asIdeal ∨ (41:O) ∈ p.asIdeal) :
    WithZero.log (p.valuation E x) = 0 := by
  have fixed := exceptional_valuation p hp x
  rw [inverted, map_inv₀] at fixed
  have equal := congrArg WithZero.log fixed
  rw [WithZero.log_inv] at equal
  omega

/-- The order condition at the good primes suffices for every prime. -/
theorem orders {β s w : E} (hw : IsPrimitiveRoot w 41)
    (hs : s = (2-(w+w⁻¹))^4/2 ∨ s = 41^3/2 ∨ s = 64*41^6)
    (hβ : β = s * ((1+w)/(1-w))) (x : Eˣ) (inverted : j (x:E) = (x:E)⁻¹)
    (good : ∀ p : HeightOneSpectrum O, p.valuation E (2*β) = 1 →
      (7:ℤ) ∣ WithZero.log (p.valuation E (x:E))) (p : HeightOneSpectrum O) :
    (7:ℤ) ∣ WithZero.log (p.valuation E (x:E)) := by
  by_cases bad : (2:O) ∈ p.asIdeal ∨ (41:O) ∈ p.asIdeal
  · rw [exceptional_order x inverted p bad]
    exact dvd_zero _
  · push Not at bad
    exact good p (good_beta hw hs hβ p
      (by simpa only [map_ofNat] using (p.valuation_eq_one_iff_notMem (K:=E)).mpr bad.1)
      (by simpa only [map_ofNat] using (p.valuation_eq_one_iff_notMem (K:=E)).mpr bad.2))

#print axioms reduction_two
#print axioms reduction_forty_one
#print axioms exceptional_ideal
#print axioms exceptional_valuation
#print axioms good_beta
#print axioms exceptional_order
#print axioms orders

end
end Proofs.Beal.FortyOneExceptional
