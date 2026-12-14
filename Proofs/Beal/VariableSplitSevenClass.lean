module

public import Proofs.Beal.VariableQuotient
public import Proofs.Beal.VariableRealFactor
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Tactic

/-! # Class number one for the seventh cyclotomic field -/

@[expose] public section
namespace Proofs.Beal.VariableSplitSevenClass
open NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors Real
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

abbrev B := CyclotomicField 7 ℚ

scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 29) := ⟨by decide⟩
scoped instance : IsCyclotomicExtension {7} ℚ B := CyclotomicField.isCyclotomicExtension 7 ℚ
scoped instance : IsCMField B :=
  IsCyclotomicExtension.Rat.isCMField B (S:={7}) ⟨7,rfl,by decide⟩

abbrev z := IsCyclotomicExtension.zeta 7 ℚ B
theorem hz : IsPrimitiveRoot z 7 := IsCyclotomicExtension.zeta_spec 7 ℚ B

/-- A reduction of ζ₇ either has order seven or lies in characteristic seven. -/
theorem residue (I : (Ideal (𝓞 B))⁰) (hi : (I : Ideal (𝓞 B)).IsPrime) :
    7 ≤ (I : Ideal (𝓞 B)).absNorm := by
  let P : Ideal (𝓞 B) := I
  have hm : P.IsMaximal := hi.isMaximal (nonZeroDivisors.coe_ne_zero I)
  let k := 𝓞 B ⧸ P
  let : Field k := Ideal.Quotient.field P
  have hn : P.absNorm ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  have hf : Nat.card k ≠ 0 := by simpa [Ideal.absNorm_eq_natCard] using hn
  let : Finite k := Nat.finite_of_card_ne_zero hf
  let : Fintype k := Fintype.ofFinite k
  rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  let g := Ideal.Quotient.mk P
  let v := g hz.toInteger
  by_cases hv : v = 1
  · have zero : ∑ i ∈ Finset.range 7, v^i = 0 := by
      simpa only [map_sum,map_pow,map_zero] using
        congrArg g (hz.toInteger_isPrimitiveRoot.geom_sum_eq_zero (by decide))
    have hzero : (7:k) = 0 := by simpa [hv] using zero
    obtain ⟨r,hr,n,hp,hcard⟩ := FiniteField.card' k
    have he : r = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
      ((CharP.cast_eq_zero_iff k r 7).mp (by exact_mod_cast hzero))
    change 7 ≤ Fintype.card k
    rw [hcard,he]
    exact Nat.le_self_pow n.ne_zero _
  have hp : IsPrimitiveRoot v 7 := IsPrimitiveRoot.iff_orderOf.mpr
    (orderOf_eq_prime (by rw [show v = g _ from rfl,←map_pow,
      hz.toInteger_isPrimitiveRoot.pow_eq_one,map_one]) hv)
  have d := hp.dvd_of_pow_eq_one _ (FiniteField.pow_card_sub_one_eq_one v (hp.ne_zero (by decide)))
  have hc : 1 < Fintype.card k := Fintype.one_lt_card
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hc) d).trans (Nat.sub_le _ _)

theorem class_number : classNumber B = 1 := by
  apply classNumber_eq_one_iff.mpr
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hi hM
  have h : (7:ℝ) ≤ (I : Ideal (𝓞 B)).absNorm := by exact_mod_cast residue I hi
  have hd : |(discr B:ℝ)| ≤ (130:ℝ)^2 := by
    rw [IsCyclotomicExtension.Rat.discr_prime 7 B]
    norm_num
  have hs := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 130)] at hs
  rw [IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 7 B,
    IsCyclotomicExtension.Rat.finrank 7 B,show Nat.totient 7 = 6 by decide] at hM
  have hp : (4/π)^3 ≤ (4/(3:ℝ))^3 := by gcongr; exact Real.pi_gt_three.le
  have hsmall := (h.trans hM).trans (mul_le_mul hp
    (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity) (by positivity))
  norm_num [Nat.factorial] at hsmall

theorem coprime : Nat.Coprime 29 (classNumber B) := by rw [class_number]; decide
theorem minus : VariableQuotient.NoInvertedClasses 29 B :=
  VariableQuotient.NoInvertedClasses.of_coprime coprime
theorem norm : VariableRealFactor.NormClasses 29 B :=
  VariableRealFactor.NormClasses.of_full coprime

#print axioms class_number
#print axioms minus
#print axioms norm

end
end Proofs.Beal.VariableSplitSevenClass
