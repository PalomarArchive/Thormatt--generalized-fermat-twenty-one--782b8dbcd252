module

public import Proofs.Beal.VariableMatrix
import all Proofs.Beal.VariableMatrix
import all Proofs.Beal.VariableFrobenius
import Mathlib.Tactic

/-! # Detecting actual local powers in the real units

At q dividing p−1 a nontrivial unit class can have a rational digit.
For an actual local q-th power the digit vanishes. Each ratio column has
coefficient zero at exponent zero, so comparison against this coefficient
in the integral power basis retains the rational direction.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorMatrix

open NumberField VariableUnits VariableRealFactor VariableFrobenius VariableSlope
open VariableMatrix (DigitData column index digit column_value constant_mod parameter
  HasDigit digit_of_ratio product_digit total)
noncomputable section
set_option maxHeartbeats 1000000

/-- Testing local q-th powers of units by multiplication by an inverse root. -/
def Detection (q : ℕ) (K : Type*) [Field K] : Prop :=
  ∀ (ε : (O K)ˣ) (w : O K), (q:O K)^2 ∣ (ε:O K)*w^q-1 → ∃ u : (O K)ˣ, ε = u^q

variable {p q : ℕ}

def entry (q : ℕ) (d : Fin p → ℤ) (inv : J p → Fin p)
    (i j : J p) : ZMod q := (column d inv j (index i) : ZMod q)

/-- The binomial differences are unchanged. The left inverse now acts
on the original columns with the zero coefficient as reference. -/
structure Certificate (p q : ℕ) [NeZero p] extends DigitData p q where
  dual : J p → J p → ZMod q
  dual_eq : ∀ i j : J p, ∑ k : J p, dual i k * entry q d inv k j =
    if i = j then 1 else 0

private theorem matrix_detection [NeZero p] (c : Certificate p q) (e : Word p q)
    (h : ∀ i : J p, ∑ j : J p, entry q c.d c.inv i j * e j = 0) : e = 0 := by
  funext i
  calc
    e i = ∑ j : J p, (if i = j then (1 : ZMod q) else 0) * e j := by simp
    _ = ∑ j : J p, (∑ k : J p, c.dual i k * entry q c.d c.inv k j) * e j := by simp_rw [c.dual_eq]
    _ = ∑ k : J p, c.dual i k * (∑ j : J p, entry q c.d c.inv k j * e j) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by simp [h]

variable [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable {z : K} (hz : IsPrimitiveRoot z p)

private theorem zero_digit (h : q < p) {w d : 𝓞 K}
    (hd : HasDigit q (sigma hz h) w d) (hr : (q : 𝓞 K)^2 ∣ w - 1) :
    (q : 𝓞 K) ∣ 2*d := by
  have hpow := lift_power (q:=q) ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hr)
  have hmap := map_dvd (sigma hz h) hr
  rw [map_pow,map_natCast,map_sub,map_one] at hmap
  have hc := dvd_sub (dvd_sub hpow hd) (dvd_mul_of_dvd_left hmap (1+2*q*d))
  rw [one_pow,show w^q - 1 - (w^q - sigma hz h w*(1+2*q*d)) -
      (sigma hz h w - 1)*(1+2*q*d) = q*(2*d) by ring,sq] at hc
  exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hq.out.ne_zero : (q : 𝓞 K) ≠ 0)).mp hc

private theorem equations_of_total (hl : 2 < q) (c : DigitData p q) (e : Word p q)
    (h : (q : 𝓞 K) ∣ 2 * total c hz.toInteger e) :
    ∀ i : J p, ∑ j, entry q c.d c.inv i j * e j = 0 := by
  let v (j : Fin p) : ℤ := ∑ i : J p, column c.d c.inv i j * (e i).val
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
  have hw : (q : 𝓞 K) ∣ digit (fun j => 2*v j) hz.toInteger := by
    rw [← hv] at h
    simpa only [digit,Int.cast_mul,Int.cast_ofNat,mul_assoc,← Finset.mul_sum] using h
  intro i
  have h0 : v 0 = 0 := by simp [v,column]
  have hh := constant_mod hz hw (index i) 0
  rw [h0,mul_zero,sub_zero] at hh
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hh
  rw [Int.cast_mul,Int.cast_ofNat] at eq
  have h₂ : (2 : ZMod q) ≠ 0 := by
    rw [← Nat.cast_two, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hl
  simpa only [v,entry,Int.cast_sum,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    using (mul_eq_zero.mp eq).resolve_left h₂

include hz in
/-- An actual local q-th power has zero digit in every retained row. -/
theorem equations (h : q < p) (hl : 2 < q) (c : DigitData p q) (units : J p → 𝓞 K)
    (hc : ∀ i, (2 - (hz.toInteger + hz.toInteger^(p-1))) * units i =
      2 - (hz.toInteger^(i.val+2) + (hz.toInteger^(p-1))^(i.val+2)))
    (e : Word p q) (w : 𝓞 K)
    (hd : (q : 𝓞 K)^2 ∣ (∏ i, units i ^ (e i).val) * w^q - 1) :
    ∀ i : J p, ∑ j, entry q c.d c.inv i j * e j = 0 := by
  have single (i : J p) : HasDigit q (sigma hz h) (units i)
      (digit c.d (hz.toInteger^(i.val+2)) - digit c.d hz.toInteger) := by
    apply digit_of_ratio c h (hq.out.odd_of_ne_two hl.ne')
      hz.toInteger_isPrimitiveRoot (sigma_gen hz h) i
    unfold parameter
    rw [← pow_mul,Nat.mul_comm (i.val+2) (p-1),pow_mul]
    exact hc i
  have word : HasDigit q (sigma hz h) (∏ i, units i ^ (e i).val) (total c hz.toInteger e) :=
    product_digit single e Finset.univ
  have power : HasDigit q (sigma hz h) (w^q) 0 := by
    simp only [HasDigit,map_pow,mul_zero,add_zero,mul_one]
    exact lift_power (frobenius_mod hz h w)
  have combined := word.mul power
  rw [add_zero] at combined
  exact equations_of_total hz hl c e (zero_digit hz h combined hd)

/-- Invert the retained matrix, then use the Dirichlet rank argument
to pass from the tested circular units to all real units. -/
theorem unit_detection (h : q < p) (hl : 2 < q) (c : Certificate p q) : Detection q K := by
  let : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p,rfl,hl.trans h⟩
  have hv := IsCyclotomicExtension.zeta_spec p ℚ K
  have independent (e : Word p q) (w : O K)
      (hd : (q:O K)^2 ∣ (unitWord hv e : O K) * w^q - 1) : e = 0 := by
    apply matrix_detection c e
    apply equations hv h hl c.toDigitData _ (circular_embed hv) e (embed K w)
    simpa only [unitWord,Units.coe_prod,Units.val_pow_eq_pow_val,map_sub,map_mul,
      map_prod,map_pow,map_natCast,map_one] using map_dvd (embed K) hd
  have basis : ∀ e : Word p q, (∃ v : (O K)ˣ, unitWord hv e = v^q) → e = 0 := by
    rintro e ⟨v,he⟩
    apply independent e (v⁻¹ : (O K)ˣ)
    rw [he,Units.val_pow_eq_pow_val,← mul_pow,Units.mul_inv]
    simp
  intro ε w hd
  obtain ⟨e,v,he⟩ := representatives hv (hq.out.odd_of_ne_two hl.ne') basis ε
  have he0 : e = 0 := by
    apply independent e ((v:O K)*w)
    rw [he,Units.val_mul,Units.val_pow_eq_pow_val,mul_assoc] at hd
    rw [mul_pow]
    exact hd
  exact ⟨v, by simpa [he0,unitWord] using he⟩

#print axioms equations
#print axioms unit_detection

end
end Proofs.Beal.VariableConductorMatrix
