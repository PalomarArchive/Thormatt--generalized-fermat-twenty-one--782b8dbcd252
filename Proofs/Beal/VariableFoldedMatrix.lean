module

public import Proofs.Beal.VariableMatrix
import all Proofs.Beal.VariableMatrix
public import Proofs.Beal.VariableAwayFrobenius
import Mathlib.Tactic

/-! # Circular unit detection without ordering the primes

The coefficient of each monomial in (1−X)^q contributes to its residue
class modulo p. Evaluating this folded vector at a primitive p-th root
recovers the full power, including when several terms land at the same
index. The remaining real-unit argument follows `VariableMatrix` and
reuses its integral power basis and product lemmas.
-/

@[expose] public section
namespace Proofs.Beal.VariableFoldedMatrix
open NumberField VariableUnits VariableRealUnit VariableAwayFrobenius VariableSlope
open VariableMatrix (index column entry digit parameter parameter_identity HasDigit
  product_digit constant_mod)
noncomputable section
set_option maxHeartbeats 1000000

variable {p q : ℕ}

/-- Coefficients of (1−X)^q in the quotient by X^p−1. -/
def folded [NeZero p] (q : ℕ) (j : Fin p) : ℤ :=
  ∑ k ∈ Finset.range (q+1), if j = Fin.ofNat p k then (-1:ℤ)^k * q.choose k else 0

theorem folded_of_lt [NeZero p] (h : q < p) (j : Fin p) :
    folded q j = (-1:ℤ)^j.val * q.choose j.val := by
  unfold folded
  rw [Finset.sum_eq_single j.val]
  · rw [ite_eq_left (Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt j.isLt]))]
  · intro k hk ne
    apply ite_eq_right
    intro he
    have val := congrArg Fin.val he
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt ((Finset.mem_range.mp hk).trans_le h)] at val
    exact ne val.symm
  · intro hj
    have hi : q < j.val := by rw [Finset.mem_range] at hj; omega
    simp [Nat.choose_eq_zero_of_lt hi]

/-- The integral binomial differences and index inverses used in the local equations. -/
structure DigitData (p q : ℕ) [NeZero p] where
  d : Fin p → ℤ
  inv : J p → Fin p
  digit_eq : ∀ j : Fin p, (q:ℤ)*(d j - d (j-Fin.ofNat p q)) =
    folded q j - (if j = 0 then 1 else 0) + (if j = (Fin.ofNat p q) then 1 else 0)
  inverse_eq : ∀ i : J p, index i * inv i = 1

/-- A binomial difference vector, modular inverses and a left inverse matrix. -/
structure Certificate (p q : ℕ) [NeZero p] where
  d : Fin p → ℤ
  inv : J p → Fin p
  dual : J p → J p → ZMod q
  digit_eq : ∀ j : Fin p, (q:ℤ)*(d j - d (j-Fin.ofNat p q)) =
    folded q j - (if j = 0 then 1 else 0) + (if j = (Fin.ofNat p q) then 1 else 0)
  inverse_eq : ∀ i : J p, index i * inv i = 1
  dual_eq : ∀ i j : J p, ∑ k : J p, dual i k * entry q d inv k j =
    if i = j then 1 else 0

def Certificate.toDigitData [NeZero p] (c : Certificate p q) : DigitData p q :=
  ⟨c.d, c.inv, c.digit_eq, c.inverse_eq⟩

/-- Preserve every old certificate in its original range. -/
def Certificate.of_lt [NeZero p] (h : q < p) (c : VariableMatrix.Certificate p q) :
    Certificate p q where
  d := c.d
  inv := c.inv
  dual := c.dual
  digit_eq j := by rw [folded_of_lt h]; exact c.digit_eq j
  inverse_eq := c.inverse_eq
  dual_eq := c.dual_eq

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

section Digit
variable {R : Type*} [CommRing R]

/-- The primitive root evaluates each bucket exactly as its original monomials. -/
theorem binomial [NeZero p] {x : R} (hx : IsPrimitiveRoot x p) (q : ℕ) :
    ∑ j : Fin p, (folded q j : R) * x^j.val = (1-x)^q := by
  simp only [folded, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm, sub_eq_add_neg, add_comm (1 : R), add_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp only [apply_ite (Int.cast), Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, Fin.val_ofNat, one_pow]
  rw [neg_pow x, show x^(i%p) = x^i by rw [hx.eq_orderOf, pow_mod_orderOf]]
  ring

private theorem shift [NeZero p] {x : R} (hx : IsPrimitiveRoot x p) (d : Fin p → ℤ) :
    ∑ j : Fin p, (d (j-Fin.ofNat p q) : R)*x^j.val = x^q*digit d x := by
  unfold digit
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.subRight (Fin.ofNat p q))
  intro j
  change _ = x^q*((d (j-Fin.ofNat p q) : R)*x^(j-Fin.ofNat p q : Fin p).val)
  rw [mul_left_comm,← pow_add,← pow_mod_orderOf x (q+_),← hx.eq_orderOf]
  have eq : Fin.ofNat p q + (j-Fin.ofNat p q : Fin p) = j := add_sub_cancel _ _
  have hv := congrArg Fin.val eq
  rw [Fin.val_add,Fin.val_ofNat,Nat.mod_add_mod] at hv
  rw [hv]

private theorem digit_formula [NeZero p] (c : DigitData p q)
    {x : R} (hx : IsPrimitiveRoot x p) :
    (1-x)^q = (1-x^q)*(1+q*digit c.d x) := by
  have hf (j : Fin p) : (q:R)*((c.d j:R)-c.d (j-Fin.ofNat p q)) =
      (folded q j : R) - (if j = 0 then 1 else 0) + (if j = (Fin.ofNat p q) then 1 else 0) := by
    simpa using congrArg (Int.castRingHom R) (c.digit_eq j)
  have he := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin p)) = _)
    (fun j _ => congrArg (· * x^j.val) (hf j))
  simp only [mul_assoc,sub_mul,add_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
    ↓reduceIte,Fin.val_zero,pow_zero,Fin.val_ofNat] at he
  have hxq : x^(q%p) = x^q := by rw [hx.eq_orderOf, pow_mod_orderOf]
  rw [shift hx c.d, binomial hx q, hxq] at he
  unfold digit at *
  linear_combination -he

private theorem column_value [NeZero p] (c : DigitData p q)
    {x : R} (hx : IsPrimitiveRoot x p) (i : J p) :
    digit (column c.d c.inv i) x = digit c.d (x^(i.val+2)) - digit c.d x := by
  simp only [digit,column,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  congr 1
  let perm : Fin p ≃ Fin p :=
    ⟨fun r => r*c.inv i, fun r => r*index i,
      fun r => by simp only [mul_assoc, mul_comm (c.inv i), c.inverse_eq, mul_one],
      fun r => by simp only [mul_assoc, c.inverse_eq, mul_one]⟩
  apply Fintype.sum_equiv perm
  intro r
  change _ = (c.d (r*c.inv i) : R) * (x^(index i).val)^(r*c.inv i).val
  rw [← pow_mul, ← pow_mod_orderOf x ((index i).val * (r*c.inv i).val), ← hx.eq_orderOf]
  have hi : (index i * (r*c.inv i)) = r := by
    rw [mul_left_comm, c.inverse_eq, mul_one]
  rw [show ((index i).val * (r*c.inv i).val)%p = r.val from congrArg Fin.val hi]

end Digit

section Integral
variable {R : Type*} [CommRing R] [IsDomain R]

variable [hp : Fact p.Prime] [hq : Fact q.Prime] (c : DigitData p q)

omit hq in
private theorem parameter_power (ho : Odd q) {x : R} (hx : IsPrimitiveRoot x p) :
    (parameter p x)^q = parameter p (x^q) * (1+q*digit c.d x)^2 := by
  have hy : (x^q)^p = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hx.pow_eq_one,one_pow]
  apply mul_left_cancel₀ (pow_ne_zero q (hx.ne_zero hp.out.ne_zero))
  rw [← mul_pow, parameter_identity hp.out.pos hx.pow_eq_one, ← mul_assoc,
    parameter_identity hp.out.pos hy,ho.neg_pow,← pow_mul,Nat.mul_comm 2 q,pow_mul,
    digit_formula c hx]
  ring

private theorem digit_of_ratio (h : q ≠ p) (ho : Odd q) {σ : R →ₐ[ℤ] R} {x u : R}
    (hx : IsPrimitiveRoot x p) (hσ : σ x = x^q) (i : J p)
    (hu : parameter p x * u = parameter p (x^(i.val+2))) :
    HasDigit q σ u (digit c.d (x^(i.val+2)) - digit c.d x) := by
  let y := x^(i.val+2)
  have hy : IsPrimitiveRoot y p := hx.pow_of_coprime _ (coprime_index i)
  have hu' : parameter p (x^q) * σ u = parameter p (y^q) := by
    have he := congrArg σ hu
    have hs : σ y = y^q := by
      dsimp only [y]
      rw [map_pow, hσ, ← pow_mul, Nat.mul_comm, pow_mul]
    change σ (parameter p x * u) = σ (parameter p y) at he
    simpa only [parameter, map_mul, map_sub, map_add, map_pow, map_ofNat, hσ, hs] using he
  have hn : parameter p (x^q) ≠ 0 := by
    have hy' := hx.pow_of_coprime q ((Nat.coprime_primes hq.out hp.out).mpr h)
    intro he
    have he' := parameter_identity hp.out.pos hy'.pow_eq_one
    rw [he, mul_zero] at he'
    exact neg_ne_zero.mpr (pow_ne_zero 2 (sub_ne_zero.mpr (hy'.ne_one hp.out.one_lt).symm)) he'.symm
  have equal : u^q * (1+q*digit c.d x)^2 = σ u * (1+q*digit c.d y)^2 := by
    apply mul_left_cancel₀ hn
    calc
      _ = parameter p (x^q) * (1+q*digit c.d x)^2 * u^q := by ring
      _ = _ := by
        rw [← parameter_power c ho hx, ← mul_pow, hu, parameter_power c ho hy, ← hu', mul_assoc]
  let X := digit c.d x
  let Y := digit c.d y
  refine ⟨u^q * (3*X^2 + 2*q*X^3) + σ u * (Y^2 - 4*Y*X - 2*q*Y^2*X), ?_⟩
  change u^q * (1+q*X)^2 = σ u * (1+q*Y)^2 at equal
  change u^q - σ u * (1+2*q*(Y-X)) = _
  linear_combination (1-2*(q:R)*X)*equal

end Integral

variable [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable {z : K} (hz : IsPrimitiveRoot z p)

private theorem scalar_digit (h : q ≠ p) {w d : 𝓞 K} {r : ℤ}
    (hd : HasDigit q (sigma hz h) w d) (hr : (q : 𝓞 K)^2 ∣ w - (r : 𝓞 K)) :
    ∃ n : ℤ, (q : 𝓞 K) ∣ (r : 𝓞 K) * 2 * d - n := by
  have hq' : (q : ℤ) ∣ r^q-r := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    rw [Int.cast_sub, Int.cast_pow, ZMod.pow_card, sub_self]
  obtain ⟨n, hn⟩ := hq'
  have hn' : (r : 𝓞 K)^q - r = (q : 𝓞 K)*n := by exact_mod_cast hn
  have hpow := lift_power (q:=q) ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hr)
  have hmap := map_dvd (sigma hz h) hr
  rw [map_pow, map_natCast, map_sub, map_intCast] at hmap
  have hc := dvd_sub (dvd_sub hpow hd) (dvd_mul_of_dvd_left hmap (1+2*q*d))
  rw [show w^q - (r : 𝓞 K)^q - (w^q - sigma hz h w*(1+2*q*d)) -
      (sigma hz h w - r)*(1+2*q*d) = q*((r : 𝓞 K)*2*d - n) by linear_combination -hn',
    sq] at hc
  exact ⟨n, (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hq.out.ne_zero : (q : 𝓞 K) ≠ 0)).mp hc⟩

private def total (c : DigitData p q) (x : 𝓞 K) (e : Word p q) :=
  ∑ i : J p, (e i).val * (digit c.d (x^(i.val+2)) - digit c.d x)

private theorem equations_of_total (hl : 2 < q) (c : DigitData p q) (e : Word p q)
    {n r : ℤ} (hr : ¬ (q : ℤ) ∣ r)
    (h : (q : 𝓞 K) ∣ (r : 𝓞 K) * 2 * total c hz.toInteger e - n) :
    ∀ i : J p, ∑ j, entry q c.d c.inv i j * e j = 0 := by
  let v (j : Fin p) : ℤ := ∑ i : J p, column c.d c.inv i j * (e i).val
  let w (j : Fin p) : ℤ := r*2*v j - if j = 0 then n else 0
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
      Int.cast_zero,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq',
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
  simpa only [v,entry,Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_zmod_val,sub_mul,Finset.sum_sub_distrib] using (mul_eq_zero.mp hq').resolve_left hne

include hz in
/-- A scalar congruence on the product forces every row of the local unit equations. -/
theorem equations (h : q ≠ p) (hl : 2 < q) (c : DigitData p q) (units : J p → 𝓞 K)
    (hc : ∀ i, (2 - (hz.toInteger + hz.toInteger^(p-1))) * units i =
      2 - (hz.toInteger^(i.val+2) + (hz.toInteger^(p-1))^(i.val+2)))
    (e : Word p q) (w : 𝓞 K) (r : ℤ) (hr : ¬ (q : ℤ) ∣ r)
    (hd : (q : 𝓞 K)^2 ∣ (∏ i, units i ^ (e i).val) * w^q - (r : 𝓞 K)) :
    ∀ i : J p, ∑ j, entry q c.d c.inv i j * e j = 0 := by
  have single (i : J p) : HasDigit q (sigma hz h) (units i)
      (digit c.d (hz.toInteger^(i.val+2)) - digit c.d hz.toInteger) := by
    apply digit_of_ratio c h (hq.out.odd_of_ne_two hl.ne')
      hz.toInteger_isPrimitiveRoot (sigma_gen hz h) i
    unfold parameter
    rw [← pow_mul, Nat.mul_comm (i.val+2) (p-1), pow_mul]
    exact hc i
  have word : HasDigit q (sigma hz h) (∏ i, units i ^ (e i).val) (total c hz.toInteger e) :=
    product_digit single e Finset.univ
  have power : HasDigit q (sigma hz h) (w^q) 0 := by
    simp only [HasDigit, map_pow, mul_zero, add_zero, mul_one]
    exact lift_power (frobenius_mod hz h w)
  have combined := word.mul power
  rw [add_zero] at combined
  obtain ⟨n, hn⟩ := scalar_digit hz h combined hd
  exact equations_of_total hz hl c e hr hn

include hz in
/-- The certificate proves the congruence test on all products of the given units. -/
theorem detect (h : q ≠ p) (hl : 2 < q) (c : Certificate p q) (units : J p → 𝓞 K)
    (hc : ∀ i, (2 - (hz.toInteger + hz.toInteger^(p-1))) * units i =
      2 - (hz.toInteger^(i.val+2) + (hz.toInteger^(p-1))^(i.val+2)))
    (e : Word p q) (w : 𝓞 K) (r : ℤ) (hr : ¬ (q : ℤ) ∣ r)
    (hd : (q : 𝓞 K)^2 ∣ (∏ i, units i ^ (e i).val) * w^q - (r : 𝓞 K)) : e = 0 := by
  exact matrix_detection c e (equations hz h hl c.toDigitData units hc e w r hr hd)

/-- Real unit detection for arbitrary distinct odd primes with a matrix certificate. -/
theorem unit_detection (h : q ≠ p) (hp' : 2 < p) (hl : 2 < q) (c : Certificate p q) : UnitDetection q K := by
  let : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p,rfl,hp'⟩
  have hv := IsCyclotomicExtension.zeta_spec p ℚ K
  exact unit_detection_of_embed hv hl
    (detect hv h hl c _ (circular_embed hv))

#print axioms folded_of_lt
#print axioms binomial
#print axioms equations
#print axioms detect
#print axioms unit_detection

end
end Proofs.Beal.VariableFoldedMatrix
