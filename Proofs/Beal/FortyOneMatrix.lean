module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import all Proofs.Beal.FortyOneFrobenius
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Circular units of conductor 41 detected modulo 49

At a primitive 41st root z the ratio (1−z)⁷/(1−z⁷) is exactly 1+7D(z),
where the coefficients of D repeat with period seven. The differences of
the conjugates D(zⁱ)−D(z) are independent even modulo rational scalars.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneMatrix

open NumberField Polynomial
open scoped BigOperators
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

private abbrev F := ZMod 7
private abbrev J := Fin 19
private abbrev G := Fin 41
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : NeZero ((41 : ℕ) : F) := ⟨by decide⟩

private def coeff (n : ℕ) : ℤ :=
  if n%7 = 1 ∨ n%7 = 5 then -1 else
  if n%7 = 2 ∨ n%7 = 4 then 2 else
  if n%7 = 3 then -3 else 0

private def digit {R : Type*} [CommRing R] (x : R) : R :=
  ∑ i : G, (coeff i.val : R)*x^i.val

private theorem digit_formula {R : Type*} [CommRing R] {x : R} (hx : x^41 = 1) :
    (1-x)^7 = (1-x^7)*(1+7*digit x) := by
  have formula : digit x =
      (-x+2*x^2-3*x^3+2*x^4-x^5)*(1+x^7+x^14+x^21+x^28+x^35) := by
    unfold digit
    rw [Fin.sum_univ_eq_sum_range (fun i => (coeff i : R)*x^i)]
    norm_num [Finset.sum_range_succ, coeff]
    ring
  rw [formula]
  linear_combination 7*x*(-x+2*x^2-3*x^3+2*x^4-x^5)*hx

private def index (i : J) : G := ⟨i.val+2, by omega⟩

-- The base-41 digits are the multiplicative inverses of 2 through 20.
private def inverse (i : J) : G :=
  Fin.ofNat 41 (4215027806537716584180851246724 / 41^i.val)

private theorem inverse_spec : ∀ i : J, index i * inverse i = 1 := by decide +kernel

private def column (i : J) (r : G) : F :=
  (coeff (r*inverse i).val : F) - (coeff r.val : F)

-- The rows subtract the coefficient at z from those at z² through z²⁰.
-- This also removes the freedom to add the geometric sum.
private def entry (i j : J) : F := column j (index i) - column j 1

-- The inverse matrix in row-major order, packed in base seven.
private def dual (i j : J) : F :=
  ((118650536492697851692635900721251331295487525267258884978170344445588146828817334232851673451630283321430596607482710271959057758070964768554536494687002976891238727822242875096943676561904710912332111938131516557044110383703675715877859897560738313125017409065098914255054899845985605488721920999056578200
    / 7^(19*i.val+j.val) % 7 : ℕ) : F)

private theorem dual_spec : ∀ i j : J, ∑ k : J, dual i k * entry k j =
    if i = j then 1 else 0 := by decide +kernel

private theorem matrix_detection (e : J → F)
    (h : ∀ i : J, ∑ j : J, entry i j * e j = 0) : e = 0 := by
  funext i
  calc
    e i = ∑ j : J, (if i = j then (1 : F) else 0) * e j := by simp
    _ = ∑ j : J, (∑ k : J, dual i k * entry k j) * e j := by simp_rw [dual_spec]
    _ = ∑ k : J, dual i k * (∑ j : J, entry k j * e j) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by simp [h]

private theorem irred : Irreducible (cyclotomic 41 F) := by
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (by decide : ¬7 ∣ 41) (dvd_refl _)
  rw [natDegree_cyclotomic, show Nat.totient 41 = 40 by decide]
  symm
  exact (orderOf_eq_iff (by decide : 0 < 40)).mpr (by decide +kernel)

section Residue
variable {L : Type*} [Field L] [Algebra (ZMod 7) L] {z : L}

private def value (z : L) (v : G → F) : L :=
  ∑ r : G, algebraMap F L (v r)*z^r.val

private theorem scalar_value (hz : IsPrimitiveRoot z 41) (v : G → F)
    (v0 : v 0 = 0) (s : F) (h : value z v = algebraMap F L s) (i : J) :
    v (index i) = v 1 := by
  have hd : (minpoly F z).natDegree = 40 := by
    rw [←hz.minpoly_eq_cyclotomic_of_irreducible irred, natDegree_cyclotomic]
    decide
  have li := linearIndependent_pow (K := F) z
  rw [hd] at li
  have hs : ∑ j : Fin 40, (v j.succ + s) • z^j.val = 0 := by
    have sum : ∑ r : G, z^r.val = 0 := by
      simpa [Fin.sum_univ_eq_sum_range] using hz.geom_sum_eq_zero (by decide : 1 < 41)
    have zero : ∑ r : G, algebraMap F L (v r + s) * z^r.val = algebraMap F L s := by
      simp only [map_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sum, mul_zero,
        add_zero]
      exact h
    rw [Fin.sum_univ_succ, v0] at zero
    simp only [zero_add, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc,
      ← Finset.sum_mul, add_eq_left, mul_eq_zero, hz.ne_zero (by decide : 41 ≠ 0),
      or_false] at zero
    simpa only [Algebra.smul_def] using zero
  have hcoord := Fintype.linearIndependent_iff.mp li _ hs
  exact add_right_cancel ((hcoord ⟨i.val+1, by omega⟩).trans (hcoord 0).symm)

private theorem column_value (hz : IsPrimitiveRoot z 41) (i : J) :
    value z (column i) = digit (z^(i.val+2)) - digit z := by
  simp only [value, column, digit, map_sub, map_intCast, sub_mul, Finset.sum_sub_distrib]
  congr 1
  let perm : G ≃ G :=
    ⟨fun r => r*inverse i, fun r => r*index i,
      fun r => by simp only [mul_assoc, mul_comm (inverse i), inverse_spec, mul_one],
      fun r => by simp only [mul_assoc, inverse_spec, mul_one]⟩
  apply Fintype.sum_equiv perm
  intro r
  change _ = (coeff (r*inverse i).val : L) * (z^(index i).val)^(r*inverse i).val
  rw [← pow_mul, ← pow_mod_orderOf z ((index i).val * (r*inverse i).val), ← hz.eq_orderOf]
  have hindex : (index i * (r*inverse i)) = r := by
    rw [mul_left_comm, inverse_spec, mul_one]
  rw [show ((index i).val * (r*inverse i).val)%41 = r.val from congrArg Fin.val hindex]

private theorem independent (hz : IsPrimitiveRoot z 41) (e : J → F) (s : F)
    (h : ∑ i : J, algebraMap F L (e i) * (digit (z^(i.val+2)) - digit z) =
      algebraMap F L s) : e = 0 := by
  let v : G → F := fun r => ∑ j : J, column j r * e j
  have v0 : v 0 = 0 := by simp [v, column]
  have ve : value z v = algebraMap F L s := by
    rw [← h]
    simp_rw [← column_value hz]
    simp only [value, v, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro r _
    ring
  apply matrix_detection e
  intro i
  simpa only [v, entry, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using
    scalar_value hz v v0 s ve i

end Residue

section Integral
variable {R : Type*} [CommRing R] [IsDomain R]

private def delta (x : R) := 2 - (x + x^40)

omit [IsDomain R] in
private theorem delta_identity {x : R} (hx : x^41 = 1) :
    x * delta x = -(1-x)^2 := by
  unfold delta
  linear_combination -hx

private theorem delta_seventh {x : R} (hx : x^41 = 1) :
    (delta x)^7 = delta (x^7) * (1+7*digit x)^2 := by
  have hn : x ≠ 0 := by
    rintro rfl
    simp at hx
  have h7 : (x^7)^41 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hx, one_pow]
  apply mul_left_cancel₀ (pow_ne_zero 7 hn)
  rw [← mul_pow, delta_identity hx, ← mul_assoc, delta_identity h7,
    (show Odd 7 by decide).neg_pow, ← pow_mul, Nat.mul_comm 2 7, pow_mul, digit_formula hx]
  ring

-- The real circular units are squares of the complex ones up to roots of
-- unity. We keep half of the logarithmic digit, hence the factor 14.
private def HasDigit (σ : R →ₐ[ℤ] R) (u d : R) : Prop :=
  (49 : R) ∣ u^7 - σ u * (1+14*d)

private theorem digit_of_ratio {σ : R →ₐ[ℤ] R} {x u : R} (hx : IsPrimitiveRoot x 41)
    (hσ : σ x = x^7) (i : J) (hu : delta x * u = delta (x^(i.val+2))) :
    HasDigit σ u (digit (x^(i.val+2)) - digit x) := by
  let y := x^(i.val+2)
  have hy : y^41 = 1 := by
    unfold y
    rw [← pow_mul, Nat.mul_comm, pow_mul, hx.pow_eq_one, one_pow]
  have hu' : delta (x^7) * σ u = delta (y^7) := by
    have h := congrArg σ hu
    have hs : σ y = y^7 := by
      dsimp only [y]
      rw [map_pow, hσ, ← pow_mul, Nat.mul_comm, pow_mul]
    change σ (delta x * u) = σ (delta y) at h
    simpa only [delta, map_mul, map_sub, map_add, map_pow, map_ofNat, hσ, hs] using h
  have hn : delta (x^7) ≠ 0 := by
    have hp := hx.pow_of_coprime 7 (by decide)
    intro he
    have h := delta_identity hp.pow_eq_one
    rw [he, mul_zero] at h
    exact neg_ne_zero.mpr (pow_ne_zero 2 (sub_ne_zero.mpr (hp.ne_one (by decide)).symm)) h.symm
  have equal : u^7 * (1+7*digit x)^2 = σ u * (1+7*digit y)^2 := by
    apply mul_left_cancel₀ hn
    calc
      _ = delta (x^7) * (1+7*digit x)^2 * u^7 := by ring
      _ = _ := by
        rw [← delta_seventh hx.pow_eq_one, ← mul_pow, hu, delta_seventh hy, ← hu', mul_assoc]
  refine ⟨u^7 * (3*digit x^2 + 14*digit x^3) +
      σ u * (digit y^2 - 4*digit y*digit x - 14*digit y^2*digit x), ?_⟩
  change u^7 - σ u * (1+14*(digit y - digit x)) = _
  linear_combination (1-14*digit x)*equal

omit [IsDomain R] in
private theorem HasDigit.mul {σ : R →ₐ[ℤ] R} {u v d e : R}
    (hu : HasDigit σ u d) (hv : HasDigit σ v e) : HasDigit σ (u*v) (d+e) := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  refine ⟨a*v^7 + σ u*(1+14*d)*b + 4*σ u*σ v*d*e, ?_⟩
  rw [mul_pow, map_mul]
  linear_combination v^7*ha + σ u*(1+14*d)*hb

omit [IsDomain R] in
private theorem HasDigit.pow {σ : R →ₐ[ℤ] R} {u d : R} (hu : HasDigit σ u d) (n : ℕ) :
    HasDigit σ (u^n) (n*d) := by
  induction n with
  | zero => simp [HasDigit]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hu

omit [IsDomain R] in
private theorem product_digit {σ : R →ₐ[ℤ] R} {u d : J → R}
    (h : ∀ i, HasDigit σ (u i) (d i)) (e : J → F) (s : Finset J) :
    HasDigit σ (∏ i ∈ s, u i ^ (e i).val) (∑ i ∈ s, (e i).val * d i) := by
  induction s using Finset.induction_on with
  | empty => simp [HasDigit]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ((h a).pow _).mul ih

end Integral

open FortyOneFrobenius
variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {41} ℚ K]
variable {z : K} (hz : IsPrimitiveRoot z 41)

private theorem scalar_digit {w d : 𝓞 K} {r : ℤ}
    (hd : HasDigit (sigma hz) w d) (hr : (49 : 𝓞 K) ∣ w - (r : 𝓞 K)) :
    ∃ n : ℤ, (7 : 𝓞 K) ∣ (r : 𝓞 K) * 2 * d - n := by
  have h7 : (7 : ℤ) ∣ r^7-r := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    rw [Int.cast_sub, Int.cast_pow, ZMod.pow_card, sub_self]
  obtain ⟨n, hn⟩ := h7
  have hn' : (r : 𝓞 K)^7 - r = 7*n := by exact_mod_cast hn
  have hpow := lift_seventh (show (7 : 𝓞 K) ∣ w - r from
    (show (7 : 𝓞 K) ∣ 49 from ⟨7, by ring⟩).trans hr)
  have hmap := map_dvd (sigma hz) hr
  rw [map_ofNat, map_sub, map_intCast] at hmap
  have hc := dvd_sub (dvd_sub hpow hd) (dvd_mul_of_dvd_left hmap (1+14*d))
  rw [show w^7 - (r : 𝓞 K)^7 - (w^7 - sigma hz w*(1+14*d)) -
      (sigma hz w - r)*(1+14*d) = 7*((r : 𝓞 K)*2*d - n) by linear_combination -hn',
    show (49 : 𝓞 K) = 7*7 by ring] at hc
  exact ⟨n, (mul_dvd_mul_iff_left (by norm_num : (7 : 𝓞 K) ≠ 0)).mp hc⟩

private def total (x : 𝓞 K) (e : J → F) :=
  ∑ i : J, (e i).val * (digit (x^(i.val+2)) - digit x)

private theorem detect_total (e : J → F) {n r : ℤ} (hr : ¬ (7 : ℤ) ∣ r)
    (h : (7 : 𝓞 K) ∣ (r : 𝓞 K) * 2 * total hz.toInteger e - n) : e = 0 := by
  let φ := cyclotomic 41 F
  let : Fact (Irreducible φ) := ⟨irred⟩
  let L := AdjoinRoot φ
  let t : L := AdjoinRoot.root φ
  let : NeZero ((41 : ℕ) : L) := NeZero.nat_of_injective (algebraMap F L).injective
  have ht : IsPrimitiveRoot t 41 := by
    apply (isRoot_cyclotomic_iff (n := 41)).mp
    simpa only [φ, map_cyclotomic] using AdjoinRoot.isRoot_root φ
  let red : 𝓞 K →ₐ[ℤ] L := hz.integralPowerBasis.lift t (by
    rw [hz.integralPowerBasis_gen, minpoly_generator hz, aeval_def,
      eval₂_eq_eval_map, map_cyclotomic]
    exact ht.isRoot_cyclotomic (by decide))
  have gen : red hz.toInteger = t := by
    unfold red
    exact (congrArg _ hz.integralPowerBasis_gen.symm).trans (PowerBasis.lift_gen ..)
  have cast (a : F) : algebraMap F L a = (a.val : L) :=
    (congrArg (algebraMap F L) (ZMod.natCast_zmod_val a)).symm.trans (map_natCast _ _)
  have eq : red (total hz.toInteger e) =
      ∑ i : J, algebraMap F L (e i) * (digit (t^(i.val+2)) - digit t) := by
    simp only [total, digit, map_sum, map_sub, map_mul, map_pow, map_natCast, map_intCast,
      gen, cast]
  have seven : (7 : L) = 0 := by
    rw [← map_ofNat (algebraMap F L) 7, show (7 : F) = 0 by decide, map_zero]
  have hp := map_dvd red h
  rw [map_ofNat, seven, zero_dvd_iff, map_sub, map_mul, map_mul, map_intCast, map_ofNat,
    map_intCast, eq, sub_eq_zero] at hp
  have hn : (r : F)*2 ≠ 0 :=
    mul_ne_zero (mt (ZMod.intCast_zmod_eq_zero_iff_dvd r 7).mp hr) (by decide)
  apply independent ht e ((n : F)/((r : F)*2))
  rw [map_div₀, eq_div_iff ((map_ne_zero (algebraMap F L)).mpr hn), map_mul, map_intCast,
    map_ofNat, map_intCast, mul_comm]
  exact hp

include hz in
/-- If the word in the nineteen real circular units times a seventh power
is congruent to a rational unit modulo 49, all exponents vanish modulo 7. -/
theorem detect (units : Fin 19 → 𝓞 K)
    (hc : ∀ i, (2 - (hz.toInteger + hz.toInteger^40)) * units i =
      2 - (hz.toInteger^(i.val+2) + (hz.toInteger^40)^(i.val+2)))
    (e : Fin 19 → ZMod 7) (w : 𝓞 K) (r : ℤ) (hr : ¬ (7 : ℤ) ∣ r)
    (hd : (49 : 𝓞 K) ∣ (∏ i, units i ^ (e i).val) * w^7 - (r : 𝓞 K)) : e = 0 := by
  have single (i : J) : HasDigit (sigma hz) (units i)
      (digit (hz.toInteger^(i.val+2)) - digit hz.toInteger) := by
    apply digit_of_ratio hz.toInteger_isPrimitiveRoot (sigma_gen hz) i
    unfold delta
    rw [← pow_mul, Nat.mul_comm (i.val+2) 40, pow_mul]
    exact hc i
  have word : HasDigit (sigma hz) (∏ i, units i ^ (e i).val) (total hz.toInteger e) :=
    product_digit single e Finset.univ
  have seventh : HasDigit (sigma hz) (w^7) 0 := by
    simp only [HasDigit, map_pow, mul_zero, add_zero, mul_one]
    exact lift_seventh (frobenius_mod_seven hz w)
  have combined := word.mul seventh
  rw [add_zero] at combined
  obtain ⟨n, hn⟩ := scalar_digit hz combined hd
  exact detect_total hz e hr hn

#print axioms detect

end
end Proofs.Beal.FortyOneMatrix
