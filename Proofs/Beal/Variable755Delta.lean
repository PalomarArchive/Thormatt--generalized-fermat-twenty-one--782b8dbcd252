module

public import Proofs.Beal.VariableConductorMatrix
import all Proofs.Beal.VariableMatrix
import Mathlib.Tactic

/-! # The real digit equation with an additional power of the conductor

An extra factor δᵏ contributes k times the original digit vector.
Folding the coefficients removes the unknown rational term and
leaves a right-hand side on the digit line.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Delta

open NumberField VariableUnits VariableRealFactor VariableFrobenius VariableSlope
open VariableMatrix (entry column index DigitData HasDigit digit constant_mod
  column_value total parameter parameter_power digit_of_ratio product_digit scalar_digit)
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable {z : K} (hz : IsPrimitiveRoot z p)

private theorem compare (hl : 2 < q) (c : DigitData p q) (e : Word p q) (k : ℕ)
    {n r : ℤ} (hr : ¬ (q : ℤ) ∣ r)
    (h : (q : 𝓞 K) ∣ (r : 𝓞 K) * 2 * (total c hz.toInteger e + k * digit c.d hz.toInteger) - n) :
    ∀ i : J p, ∑ j, entry q c.d c.inv i j * e j = -(k:ZMod q)*((c.d (index i):ZMod q) - c.d 1) := by
  let v (j : Fin p) : ℤ := ∑ i : J p, column c.d c.inv i j * (e i).val
  let w (j : Fin p) : ℤ := r*2*(v j + k * c.d j) - if j = 0 then n else 0
  have hv : digit v hz.toInteger = total c hz.toInteger e := by
    unfold total
    simp_rw [← column_value c hz.toInteger_isPrimitiveRoot]
    simp only [digit,v,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hw : (q : 𝓞 K) ∣ digit w hz.toInteger := by
    rw [← hv] at h
    simpa only [digit,w,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,apply_ite (Int.cast),
      Int.cast_zero,Int.cast_natCast,Int.cast_add,add_mul,Finset.sum_add_distrib,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,↓reduceIte,Fin.val_zero,pow_zero,mul_one,mul_assoc,← Finset.mul_sum] using h
  intro i
  have hh := constant_mod hz hw (index i) 1
  have h0 : index i ≠ 0 := by intro hi; have he := congrArg Fin.val hi; simp [index] at he
  have h1 : (1 : Fin p) ≠ 0 := by
    intro hi
    have he := congrArg Fin.val hi
    change 1 % p = 0 at he
    rw [Nat.mod_eq_of_lt hp.out.one_lt] at he
    exact one_ne_zero he
  simp only [w,ite_eq_right h0,ite_eq_right h1,sub_zero,← mul_sub] at hh
  have hq' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hh
  have h₂ : (2 : ZMod q) ≠ 0 := by
    rw [← Nat.cast_two, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hl
  rw [Int.cast_mul,Int.cast_mul,Int.cast_ofNat] at hq'
  have hne := mul_ne_zero (mt (ZMod.intCast_zmod_eq_zero_iff_dvd r q).mp hr) h₂
  have last := (mul_eq_zero.mp hq').resolve_left hne
  rw [Int.cast_sub, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul,
    Int.cast_natCast] at last
  have eq : ((v (index i):ℤ) : ZMod q) - v 1 =
      -(k:ZMod q)*((c.d (index i):ZMod q) - c.d 1) := by
    linear_combination last
  simpa only [v,entry,Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_zmod_val,sub_mul,Finset.sum_sub_distrib] using eq

private theorem digit_delta (h : q < p) (hl : 2 < q) (c : DigitData p q) :
    HasDigit q (sigma hz h) (parameter p hz.toInteger) (digit c.d hz.toInteger) := by
  unfold HasDigit
  rw [parameter_power c h (hq.out.odd_of_ne_two hl.ne') hz.toInteger_isPrimitiveRoot]
  have hs : sigma hz h (parameter p hz.toInteger) = parameter p (hz.toInteger^q) := by
    simp only [parameter,map_sub,map_ofNat,map_add,map_pow,sigma_gen]
  rw [hs]
  exact ⟨parameter p (hz.toInteger^q) * (digit c.d hz.toInteger)^2,by ring⟩

theorem folded [IsCMField K] (h : q < p) (hl : 2 < q) (c : DigitData p q)
    (e : Word p q) (k : ℕ) (w : O K) (r : ℤ) (hr : ¬ (q:ℤ) ∣ r)
    (hd : (q:O K)^2 ∣ delta hz^k * ((unitWord hz e:O K)*w^q) - (r:O K)) :
    ∀ i : J p, ∑ j, entry q c.d c.inv i j * e j =
      -(k:ZMod q)*((c.d (index i):ZMod q) - c.d 1) := by
  let units (i : J p) := embed K (circular hz i : O K)
  have hc := circular_embed hz
  have single (i : J p) : HasDigit q (sigma hz h) (units i)
      (digit c.d (hz.toInteger^(i.val+2)) - digit c.d hz.toInteger) := by
    apply digit_of_ratio c h (hq.out.odd_of_ne_two hl.ne')
      hz.toInteger_isPrimitiveRoot (sigma_gen hz h) i
    unfold parameter
    rw [← pow_mul, Nat.mul_comm (i.val+2) (p-1), pow_mul]
    exact hc i
  have word : HasDigit q (sigma hz h) (∏ i, units i ^ (e i).val) (total c hz.toInteger e) :=
    product_digit single e Finset.univ
  have power : HasDigit q (sigma hz h) (embed K w ^q) 0 := by
    simp only [HasDigit, map_pow, mul_zero, add_zero, mul_one]
    exact lift_power (frobenius_mod hz h (embed K w))
  have combined := (word.mul power).mul ((digit_delta hz h hl c).pow k)
  rw [add_zero] at combined
  have lift : embed K (delta hz) = parameter p hz.toInteger := by
    apply RingOfIntegers.ext
    change algebraMap (O K) K (delta hz) = 2 - (z+z^(p-1))
    rw [map_delta,show z^(p-1) = z⁻¹ by
      apply eq_inv_of_mul_eq_one_left
      rw [←pow_succ,Nat.sub_add_cancel hp.out.one_le,hz.pow_eq_one]]
  have dh := map_dvd (embed K) hd
  simp only [map_pow,map_natCast,map_sub,map_mul,lift,map_intCast,
    unitWord,Units.coe_prod,Units.val_pow_eq_pow_val,map_prod] at dh
  rw [mul_comm ((parameter p hz.toInteger)^k)] at dh
  obtain ⟨n,hn⟩ := scalar_digit hz h combined dh
  exact compare hz hl c e k hr hn

#print axioms folded
end
end Proofs.Beal.Variable755Delta
