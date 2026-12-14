module

public import Proofs.Beal.FortyOneBranches
public import Proofs.Beal.NinetySevenQuadraticFactor
import all Proofs.Beal.NinetySevenQuadraticFactor
import Mathlib.Tactic

/-! # Seventh powers in the real cyclotomic field of conductor 41

Separate the quadratic factor inside the ring of integers, removing exactly
one factor of 2 − t when 41 divides the sum. The seventh-power ideal is
unconditional. Extracting an element uses the real class and unit hypotheses.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneRealFactor
open NumberField
open NinetySevenQuadraticFactor (homogeneous slope expansion sum_coprime_product)
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

section Algebra
variable {R : Type*} [CommRing R]

/-- The trace polynomial of a primitive 41st root. -/
def traceRelation (t : R) : R :=
  t^20 + t^19 - 19*t^18 - 18*t^17 + 153*t^16 + 136*t^15 - 680*t^14 - 560*t^13 + 1820*t^12
       + 1365*t^11 - 3003*t^10 - 2002*t^9 + 3003*t^8 + 1716*t^7 - 1716*t^6 - 792*t^5 + 495*t^4
       + 165*t^3 - 55*t^2 - 10*t + 1

private def derivative (t : R) : R :=
  20*t^19 + 19*t^18 - 342*t^17 - 306*t^16 + 2448*t^15 + 2040*t^14 - 9520*t^13 - 7280*t^12
       + 21840*t^11 + 15015*t^10 - 30030*t^9 - 18018*t^8 + 24024*t^7 + 12012*t^6 - 10296*t^5
       - 3960*t^4 + 1980*t^3 + 495*t^2 - 110*t - 10

private theorem derivative_dvd {t : R} (ht : traceRelation t = 0) :
    derivative t ∣ 41 := by
  refine ⟨2*t^19 + t^18 - 37*t^17 - 17*t^16 + 288*t^15 + 120*t^14 - 1225*t^13 - 455*t^12 + 3094*t^11
       + 1001*t^10 - 4719*t^9 - 1287*t^8 + 4224*t^7 + 924*t^6 - 2046*t^5 - 330*t^4 + 450*t^3
       + 45*t^2 - 29*t - 1, ?_⟩
  unfold derivative
  unfold traceRelation at ht
  linear_combination -(40*t^18 + 18*t^17 - 663*t^16 - 272*t^15 + 4560*t^14 + 1680*t^13 - 16835*t^12 - 5460*t^11
       + 36036*t^10 + 10010*t^9 - 45045*t^8 - 10296*t^7 + 31416*t^6 + 5544*t^5 - 10890*t^4
       - 1320*t^3 + 1440*t^2 + 90*t - 31) * ht

private def shiftCoeff (x : R) : R :=
  x^18 - 19*x^17 + 222*x^16 - 1785*x^15 + 10472*x^14 - 46376*x^13 + 158224*x^12 - 420732*x^11
       + 876525*x^10 - 1430715*x^9 + 1820910*x^8 - 1789515*x^7 + 1337220*x^6 - 742900*x^5
       + 297160*x^4 - 81719*x^3 + 14421*x^2 - 1463*x + 70

private theorem shift_identity (x : R) :
    x ^ 20 = traceRelation (2 - x) + 41 * (x * shiftCoeff x - 1) := by
  unfold traceRelation shiftCoeff
  ring

-- The norm form has coefficients of the trace polynomial with alternate signs.
private def coeffs : List ℤ :=
  [1, 10, -55, -165, 495, 792, -1716, -1716, 3003, 2002, -3003, -1365, 1820, 560, -680, -136, 153, 18, -19, -1, 1]

private def normForm (A B : R) : R := homogeneous coeffs A B

private theorem factor_sum (a b : R) :
    (a + b) * normForm (a ^ 2 + b ^ 2) (a * b) = a ^ 41 + b ^ 41 := by
  simp [normForm, coeffs, homogeneous]
  ring

private theorem separate {t : R} (ht : traceRelation t = 0) (A B : R) :
    ∃ H, normForm A B = (A + t * B) * (-derivative t * B ^ 19 + (A + t * B) * H) := by
  have val : homogeneous coeffs (-t * B) B = traceRelation t * B ^ 20 := by
    simp [coeffs, homogeneous, traceRelation]
    ring
  have der : slope coeffs (-t * B) B = -derivative t * B ^ 19 := by
    simp [coeffs, homogeneous, NinetySevenQuadraticFactor.slope, derivative]
    ring
  obtain ⟨H, hH⟩ := expansion coeffs (-t * B) B (A + t * B)
  rw [show -t * B + (A + t * B) = A by ring, val, der, ht, zero_mul, zero_add] at hH
  exact ⟨H, by unfold normForm; linear_combination hH⟩

end Algebra

abbrev C41 := CyclotomicField 41 ℚ
abbrev K := ↥(maximalRealSubfield C41)
abbrev O := 𝓞 K

private instance : NeZero ((41 : ℕ) : ℚ) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 41) := ⟨by decide⟩
instance : IsCyclotomicExtension {41} ℚ C41 := CyclotomicField.isCyclotomicExtension 41 ℚ
instance : IsCMField C41 :=
  IsCyclotomicExtension.Rat.isCMField C41 (S := {41}) ⟨41, rfl, by decide⟩

theorem degree_real : Module.finrank ℚ K = 20 := by
  have h := Module.finrank_mul_finrank ℚ K C41
  rw [Algebra.IsQuadraticExtension.finrank_eq_two K C41, IsCyclotomicExtension.Rat.finrank 41 C41,
    Nat.totient_prime (by decide)] at h
  omega

abbrev zeta := IsCyclotomicExtension.zeta 41 ℚ C41
theorem primitive : IsPrimitiveRoot zeta 41 := IsCyclotomicExtension.zeta_spec 41 ℚ C41

def realTrace : K :=
  ⟨zeta + zeta⁻¹, by
    intro φ
    have h : (φ zeta) ^ 41 = 1 := by rw [← map_pow, primitive.pow_eq_one, map_one]
    have hc : star (φ zeta) = (φ zeta)⁻¹ :=
      (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one h (by decide))).symm
    rw [map_add, map_inv₀, star_add, star_inv₀, hc, inv_inv, add_comm]⟩

def integralTrace : O :=
  ⟨realTrace, isIntegral_algebraMap_iff (B := C41) |>.mp
    (show IsIntegral ℤ (zeta + zeta⁻¹) from
      (primitive.isIntegral (by decide)).add (primitive.inv.isIntegral (by decide)))⟩

private theorem root_relation {F : Type*} [Field F] {z : F} (h : IsPrimitiveRoot z 41) :
    traceRelation (z + z⁻¹) = 0 := by
  have hn := h.ne_zero (by decide)
  have id : (z - 1) * z ^ 20 * traceRelation (z + z⁻¹) = z ^ 41 - 1 := by
    unfold traceRelation
    field_simp
    ring
  rw [h.pow_eq_one, sub_self] at id
  exact (mul_eq_zero.mp id).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr (h.ne_one (by decide))) (pow_ne_zero _ hn))

theorem trace_is_root : traceRelation integralTrace = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  exact root_relation primitive

abbrev delta : O := 2 - integralTrace

def quadratic (a b : ℤ) : O := (a : O) ^ 2 + (b : O) ^ 2 + integralTrace * (a * b)

theorem quadratic_field (a b : ℤ) :
    (quadratic a b : K) = FortyOneBranches.quadratic realTrace a b := by
  change algebraMap O K (quadratic a b) = _
  simp only [quadratic, FortyOneBranches.quadratic, map_add, map_mul, map_pow, map_intCast]
  rw [show algebraMap O K integralTrace = realTrace from rfl]
  ring

/-- The Eisenstein shift at 2 expresses 41 as a unit times δ²⁰. -/
theorem ramification_scale : ∃ v : Oˣ, (41 : O) = (v : O) * delta ^ 20 := by
  let u := delta * shiftCoeff delta - 1
  have eqn : delta ^ 20 = 41 * u := by
    simpa only [delta, sub_sub_cancel, trace_is_root, zero_add, u] using shift_identity delta
  have cop : IsCoprime u delta := ⟨-1, shiftCoeff delta, by dsimp [u]; ring⟩
  obtain ⟨v, hv⟩ := cop.pow_right.isUnit_of_dvd
    (show u ∣ delta ^ 20 from ⟨41, eqn.trans (mul_comm _ _)⟩)
  refine ⟨v⁻¹, ?_⟩
  rw [eqn, ← hv, mul_left_comm, Units.inv_mul, mul_one]

theorem delta_dvd : delta ∣ (41 : O) := by
  obtain ⟨v, hv⟩ := ramification_scale
  rw [hv]
  exact (dvd_pow_self _ (by decide : 20 ≠ 0)).trans (dvd_mul_left _ _)

theorem delta_ne_zero : delta ≠ 0 :=
  ne_zero_of_dvd_ne_zero (by norm_num : (41 : O) ≠ 0) delta_dvd

private theorem quadratic_split (a b : ℤ) :
    quadratic a b = ((a : O) + b) ^ 2 - delta * ((a : O) * b) := by
  unfold delta quadratic
  ring

private theorem remove_delta {a b : ℤ} {e : ℕ} (hab : IsCoprime a b)
    (cases : e = 0 ∨ e = 1) (ram : e = 1 ↔ (41 : ℤ) ∣ a + b) :
    ∃ G : O, quadratic a b = delta ^ e * G ∧ IsCoprime G 41 := by
  rcases cases with rfl | rfl
  · have hs : IsCoprime (a + b) (41 : ℤ) :=
      ((show Prime (41 : ℤ) by norm_num).coprime_iff_not_dvd.mpr
        (fun h => Nat.zero_ne_one (ram.mpr h))).symm
    have cop : IsCoprime ((a : O) + b) (41 : O) := by simpa using hs.intCast (R := O)
    have hd : IsCoprime (quadratic a b) delta := by
      rw [quadratic_split, sub_eq_add_neg, ← mul_neg]
      exact ((cop.of_isCoprime_of_dvd_right delta_dvd).pow_left (m := 2)).add_mul_left_left _
    obtain ⟨v, hv⟩ := ramification_scale
    refine ⟨quadratic a b, by simp, ?_⟩
    rw [hv]
    exact IsCoprime.mul_right ⟨0, ↑v⁻¹, by simp⟩ hd.pow_right
  · obtain ⟨k, hk⟩ := ram.mp rfl
    obtain ⟨l, hl⟩ := delta_dvd
    have h : (a : O) + b = 41 * (k : O) := by exact_mod_cast hk
    have hcop : IsCoprime (41 : O) ((a : O) * b) :=
      (sum_coprime_product (show IsCoprime (a : O) (b : O) from hab.intCast)
        ).of_isCoprime_of_dvd_left ⟨_, h⟩
    refine ⟨-((a : O) * b) + 41 * (l * (k : O) ^ 2), ?_,
      hcop.symm.neg_left.add_mul_left_left _⟩
    rw [quadratic_split, h, pow_one]
    linear_combination 41 * (k : O) ^ 2 * hl

/-- Separating G from the other trace conjugates uses the derivative bound.
The argument also removes the powers of 41 in the rational norm equation. -/
private theorem separated {a b G v : O} {e : ℕ}
    (hab : IsCoprime a b) (gp : IsCoprime G 41) (hv : v ≠ 0)
    (hQ : a ^ 2 + b ^ 2 + integralTrace * (a * b) = delta ^ e * G)
    (hnorm : normForm (a ^ 2 + b ^ 2) (a * b) = 41 ^ e * v ^ 7) :
    ∃ E : O, G * E = v ^ 7 ∧ IsCoprime G E := by
  let Q := a ^ 2 + b ^ 2 + integralTrace * (a * b)
  have lab : IsCoprime Q (a * b) := by
    apply IsCoprime.mul_right
    · convert hab.symm.pow_left (m := 2) |>.add_mul_left_left (a + integralTrace * b) using 1
      unfold Q
      ring
    · convert hab.pow_left (m := 2) |>.add_mul_left_left (b + integralTrace * a) using 1
      unfold Q
      ring
  have gab := lab.of_isCoprime_of_dvd_left
    (show G ∣ Q from ⟨delta ^ e, hQ.trans (mul_comm _ _)⟩)
  obtain ⟨H, hH⟩ := separate trace_is_root (a ^ 2 + b ^ 2) (a * b)
  let D := -derivative integralTrace * (a * b) ^ 19 + Q * H
  have hQD : Q * D = 41 ^ e * v ^ 7 := hH.symm.trans hnorm
  have hGD : G * (delta ^ e * D) = 41 ^ e * v ^ 7 := by
    rw [← hQD]
    unfold Q
    rw [hQ]
    ring
  have gn : G ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hGD
    exact mul_ne_zero (pow_ne_zero e (by norm_num : (41 : O) ≠ 0)) (pow_ne_zero 7 hv) hGD.symm
  obtain ⟨E, hE⟩ := gp.pow_right.dvd_of_dvd_mul_left
    (show G ∣ 41 ^ e * v ^ 7 from ⟨_, hGD.symm⟩)
  have hcancel : delta ^ e * D = 41 ^ e * E := by
    apply mul_left_cancel₀ gn
    rw [hGD, hE]
    ring
  have gd : IsCoprime G D := by
    have hp := (gp.of_isCoprime_of_dvd_right (derivative_dvd trace_is_root)).neg_right
    convert (hp.mul_right (gab.pow_right (n := 19))).add_mul_left_right (delta ^ e * H) using 1
    dsimp [D, Q]
    rw [hQ]
    ring
  exact ⟨E, hE.symm, ((gp.of_isCoprime_of_dvd_right delta_dvd).pow_right.mul_right gd
    ).of_isCoprime_of_dvd_right (show E ∣ delta ^ e * D from ⟨41 ^ e, by rw [hcancel, mul_comm]⟩)⟩

/-- The ideal of Q/δᵉ in the real field is a seventh power. Neither a class
number nor a unit condition is needed for this conclusion. -/
theorem power_ideal {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a ^ 41 + b ^ 41 = c ^ 7) (hn : a * b * c ≠ 0) :
    ∃ (G : O) (I : Ideal O), quadratic a b = (if (41 : ℤ) ∣ a + b then delta else 1) * G ∧
      IsCoprime G 41 ∧ I ^ 7 = Ideal.span {G} := by
  obtain ⟨hab, e, u, v, cases, _, ram, hV, _, _, vne⟩ := FortyOneBranches.integer_factors hg he hn
  obtain ⟨G, hG, hcop⟩ := remove_delta hab cases ram
  have hsum : a + b ≠ 0 := by
    intro hs
    have prod := (NinetySevenRationalDescent.factor_sum (by decide : Odd 41) a b).trans he
    rw [hs, zero_mul] at prod
    exact pow_ne_zero 7 (right_ne_zero_of_mul hn) prod.symm
  have hprod := (NinetySevenRationalDescent.factor_sum (by decide : Odd 41) a b).trans he
  rw [hV] at hprod
  have hnorm : normForm ((a : O) ^ 2 + (b : O) ^ 2) ((a : O) * b) =
      41 ^ e * (v : O) ^ 7 := by
    apply mul_left_cancel₀ (show (a : O) + b ≠ 0 by exact_mod_cast hsum)
    rw [factor_sum]
    exact_mod_cast he.trans hprod.symm
  obtain ⟨E, prod, cop⟩ := separated hab.intCast hcop
    (by exact_mod_cast vne : (v : O) ≠ 0) hG hnorm
  have gcd := Ideal.isCoprime_iff_gcd.mp ((Ideal.isCoprime_span_singleton_iff G E).mpr cop)
  have hp : Ideal.span {G} * Ideal.span {E} = (Ideal.span {(v : O)}) ^ 7 := by
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow, prod]
  obtain ⟨I, hi⟩ := exists_associated_pow_of_mul_eq_pow (gcd ▸ isUnit_one) hp
  refine ⟨G, I, ?_, hcop, associated_iff_eq.mp hi⟩
  rw [hG]
  rcases cases with rfl | rfl <;> simp [← ram]

/-- The sole use of the real class number is to principalize the root ideal. -/
theorem unit_representation (classes : Nat.Coprime 7 (classNumber K)) {a b c : ℤ}
    (hg : Int.gcd (Int.gcd a b) c = 1) (he : a ^ 41 + b ^ 41 = c ^ 7)
    (hn : a * b * c ≠ 0) :
    ∃ (ε : Oˣ) (w : O), quadratic a b =
      (if (41 : ℤ) ∣ a + b then delta else 1) * ((ε : O) * w ^ 7) := by
  obtain ⟨G, I, hG, _, hi⟩ := power_ideal hg he hn
  have powPrincipal : (I ^ 7).IsPrincipal := hi ▸ ⟨G, rfl⟩
  obtain ⟨w, hw⟩ := Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime classes powPrincipal
  rw [hw, Ideal.span_singleton_pow] at hi
  obtain ⟨ε, hε⟩ := Ideal.span_singleton_eq_span_singleton.mp hi
  exact ⟨ε, w, by rw [hG, ← hε, mul_comm (w ^ 7)]⟩

/-- Detection of a real unit class by its residue modulo 49, modulo rational
scalars and seventh powers. This is the unit hypothesis in this reduction. -/
def UnitDetection : Prop :=
  ∀ (ε : Oˣ) (w : O) (r : ℤ), ¬ (7 : ℤ) ∣ r →
    (49 : O) ∣ (ε : O) * w ^ 7 - (r : O) → ∃ u : Oˣ, ε = u ^ 7

private theorem extract_root (detect : UnitDetection) {ε : Oˣ} {w : O} {r : ℤ}
    (hr : ¬ (7 : ℤ) ∣ r) (h : (49 : O) ∣ (ε : O) * w ^ 7 - (r : O)) :
    ∃ y : O, (ε : O) * w ^ 7 = y ^ 7 := by
  obtain ⟨u, rfl⟩ := detect ε w r hr h
  exact ⟨u * w, by rw [mul_pow, Units.val_pow_eq_pow_val]⟩

theorem axis_root (classes : Nat.Coprime 7 (classNumber K)) (detect : UnitDetection)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a ^ 41 + b ^ 41 = c ^ 7)
    (hn : a * b * c ≠ 0) (hs : ¬ (41 : ℤ) ∣ a + b) (ha : (49 : ℤ) ∣ a * b) :
    ∃ y : O, quadratic a b = y ^ 7 := by
  have hcop := sum_coprime_product (FortyOneBranches.integer_factors hg he hn).1
  have h7 : ¬ (7 : ℤ) ∣ (a + b) ^ 2 := by
    intro h
    have h₁ := (show Prime (7 : ℤ) by norm_num).dvd_of_dvd_pow h
    exact (show Prime (7 : ℤ) by norm_num).not_isUnit
      (hcop.isUnit_of_dvd' h₁ ((by decide : (7 : ℤ) ∣ 49).trans ha))
  obtain ⟨ε, w, hQ⟩ := unit_representation classes hg he hn
  simp only [hs, ↓reduceIte, one_mul] at hQ
  rw [hQ]
  apply extract_root detect h7
  rw [← hQ, quadratic_split, Int.cast_pow, Int.cast_add, sub_right_comm, sub_self, zero_sub]
  have ha' := map_dvd (algebraMap ℤ O) ha
  simp only [map_mul, map_ofNat, algebraMap_int_eq] at ha'
  exact dvd_neg.mpr (dvd_mul_of_dvd_right ha' _)

private theorem diagonal_root (detect : UnitDetection) {a b : ℤ} {ε : Oˣ} {w : O}
    (k : ℕ) (hd : (49 : ℤ) ∣ a + b) (hu : ¬ (7 : ℤ) ∣ a * b)
    (hQ : 41 ^ k * quadratic a b = delta * ((ε : O) * w ^ 7)) :
    ∃ y : O, 41 ^ k * quadratic a b = delta * y ^ 7 := by
  have hr : ¬ (7 : ℤ) ∣ -(41 ^ k * (a * b)) := by
    rw [dvd_neg]
    intro h
    have p : Prime (7 : ℤ) := by norm_num
    exact (by decide : ¬ (7 : ℤ) ∣ 41) (p.dvd_of_dvd_pow ((p.dvd_or_dvd h).resolve_right hu))
  have cop : IsCoprime (49 : O) delta := by
    have h : IsCoprime (49 : O) 41 := ⟨-5, 6, by norm_num⟩
    exact h.of_isCoprime_of_dvd_right delta_dvd
  have congr : (49 : O) ∣ (ε : O) * w ^ 7 - ((-(41 ^ k * (a * b)) : ℤ) : O) := by
    apply cop.dvd_of_dvd_mul_left
    rw [mul_sub, ← hQ, quadratic_split]
    push_cast
    have hd' := map_dvd (algebraMap ℤ O) hd
    simp only [map_add, map_ofNat, algebraMap_int_eq] at hd'
    change (49 : O) ∣ (a : O) + b at hd'
    convert dvd_mul_of_dvd_right
      (hd'.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) ((41:O) ^ k) using 1
    ring
  obtain ⟨y, hy⟩ := extract_root detect hr congr
  exact ⟨y, by rw [hQ, hy]⟩

theorem unramified_root (classes : Nat.Coprime 7 (classNumber K)) (detect : UnitDetection)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a ^ 41 + b ^ 41 = c ^ 7)
    (hn : a * b * c ≠ 0) (hs : ¬ (41 : ℤ) ∣ a + b)
    (hd : (49 : ℤ) ∣ a + b) (hu : ¬ (7 : ℤ) ∣ a * b) :
    ∃ y : O, 41 ^ 6 * quadratic a b = delta * y ^ 7 := by
  obtain ⟨ε, w, hQ⟩ := unit_representation classes hg he hn
  simp only [hs, ↓reduceIte, one_mul] at hQ
  obtain ⟨v, hv⟩ := ramification_scale
  apply diagonal_root detect (ε := v ^ 6 * ε) (w := delta ^ 17 * w) 6 hd hu
  rw [hQ, hv, Units.val_mul, Units.val_pow_eq_pow_val]
  ring

theorem ramified_root (classes : Nat.Coprime 7 (classNumber K)) (detect : UnitDetection)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a ^ 41 + b ^ 41 = c ^ 7)
    (hn : a * b * c ≠ 0) (hs : (41 : ℤ) ∣ a + b)
    (hd : (49 : ℤ) ∣ a + b) (hu : ¬ (7 : ℤ) ∣ a * b) :
    ∃ y : O, quadratic a b = delta * y ^ 7 := by
  obtain ⟨ε, w, hQ⟩ := unit_representation classes hg he hn
  simp only [hs, ↓reduceIte] at hQ
  simpa only [pow_zero, one_mul] using
    diagonal_root detect (ε := ε) (w := w) 0 hd hu (by simpa using hQ)

#print axioms degree_real
#print axioms trace_is_root
#print axioms quadratic_field
#print axioms ramification_scale
#print axioms power_ideal
#print axioms unit_representation
#print axioms axis_root
#print axioms unramified_root
#print axioms ramified_root

end
end Proofs.Beal.FortyOneRealFactor
