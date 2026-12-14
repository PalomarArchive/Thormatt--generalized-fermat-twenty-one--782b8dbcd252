module

public import Proofs.Beal.NinetySevenClassBound
public import Proofs.Beal.SeventeenIdealCount
public import Proofs.Beal.SeventeenCharacterEulerFactors
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

/-! # From the conductor-485 Dedekind residue to a finite product

We work on the field of the exponent-97 descent, count ideals at each prime
power, and match their Euler factors with primitive Dirichlet characters.
Only the trivial character contributes a pole at one.
-/

@[expose] public section
namespace Proofs.Beal.NinetySevenZetaResidue

open Ideal NumberField UniqueFactorizationMonoid Finset DirichletCharacter
open NinetySevenCharacterIdeal (E O NoInvertedFiveClasses)
open NinetySevenClassBound (orbitUnits multiplier criterion_of_index_formula)
open SeventeenIdealCount
open SeventeenCharacterEulerFactors (primitive_value all_character_factor remove_ramified_prime)
open scoped Classical PowerSeries Topology
noncomputable section
set_option maxRecDepth 6000
set_option exponentiation.threshold 512

abbrev primesAbove (p : ℕ) := (span {(p:ℤ)}).primesOver O
local instance overFintype (p : ℕ) : Fintype (primesAbove p) :=
  (Algebra.QuasiFinite.finite_primesOver _).fintype
private local instance galois : IsGalois ℚ E := IsCyclotomicExtension.isGalois {485} ℚ E

/-- The prime-to-p part of 485 determines the residue degree. -/
def degree (p : ℕ) : ℕ :=
  if p = 5 then 96 else if p = 97 then 4 else orderOf (p : ZMod 485)

/-- The size of the inertia subgroup at p. -/
def ramification (p : ℕ) : ℕ := if p = 5 then 4 else if p = 97 then 96 else 1

private theorem order_five : orderOf (5 : ZMod 97) = 96 := by
  apply (orderOf_eq_iff (by decide : 0 < 96)).2
  refine ⟨by decide, fun m hm hpos => ?_⟩
  exact (show ∀ i : Fin 96, 0 < i.val → (5 : ZMod 97)^i.val ≠ 1 by decide) ⟨m, hm⟩ hpos
private theorem order_ninety_seven : orderOf (97 : ZMod 5) = 4 :=
  orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)

/-- Both splitting invariants concern the prime ideal (p) of ℤ. -/
theorem splitting (p : ℕ) [hp : Fact p.Prime] :
    (span {(p:ℤ)}).inertiaDegIn O = degree p ∧
    (span {(p:ℤ)}).ramificationIdxIn O = ramification p := by
  by_cases h5 : p=5
  · subst p
    constructor
    · simpa [degree, order_five] using
        IsCyclotomicExtension.Rat.inertiaDegIn_eq 485 E (p:=5) (m:=97) (k:=0) (by decide) (by decide)
    · simpa [ramification] using
        IsCyclotomicExtension.Rat.ramificationIdxIn_eq 485 E (p:=5) (m:=97) (k:=0) (by decide) (by decide)
  by_cases h97 : p=97
  · subst p
    constructor
    · simpa [degree, order_ninety_seven] using
        IsCyclotomicExtension.Rat.inertiaDegIn_eq 485 E (p:=97) (m:=5) (k:=0) (by decide) (by decide)
    · simpa [ramification] using
        IsCyclotomicExtension.Rat.ramificationIdxIn_eq 485 E (p:=97) (m:=5) (k:=0) (by decide) (by decide)
  have cop : ¬p ∣ 485 := by
    intro h
    rcases hp.out.dvd_mul.mp (show p ∣ 5*97 from h) with h|h
    · exact h5 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp h)
    · exact h97 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp h)
  simpa [degree, ramification, h5, h97] using
    And.intro (IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p E (m:=485) cop)
      (IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p E (m:=485) cop)

/-- The factor exponent is the cardinality of the set of prime ideals above p. -/
theorem prime_count (p : ℕ) [Fact p.Prime] :
    (primesAbove p).ncard = 384 / (ramification p * degree p) := by
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (span {(p:ℤ)}) O Gal(E/ℚ)
  rw [IsGalois.card_aut_eq_finrank, IsCyclotomicExtension.Rat.finrank 485 E,
    (splitting p).1, (splitting p).2] at h
  change (primesAbove p).ncard * (ramification p * degree p) = 384 at h
  exact Nat.eq_div_of_mul_eq_right (fun zero => by simp [zero] at h) ((mul_comm ..).trans h)

theorem prime_norm (p : ℕ) [Fact p.Prime] (P : primesAbove p) :
    Ideal.absNorm P.1 = p ^ degree p := by
  have := P.2.1
  have := P.2.2
  rw [←Ideal.pow_inertiaDeg p P.1,
    ←Ideal.inertiaDegIn_eq_inertiaDeg (span {(p:ℤ)}) P.1 Gal(E/ℚ), (splitting p).1]

variable {p : ℕ} [hp : Fact p.Prime]

private theorem degree_pos : 0 < degree p := by
  have : IsGalois ℚ E := IsCyclotomicExtension.isGalois {485} ℚ E
  rw [←(splitting p).1, Nat.pos_iff_ne_zero]
  exact Ideal.inertiaDegIn_ne_zero Gal(E/ℚ)

private def idealProduct (L : Multiset (primesAbove p)) : Ideal O :=
  (L.map Subtype.val).prod

private theorem norm_product (L : Multiset (primesAbove p)) :
    (idealProduct L).absNorm = p ^ (degree p * L.card) := by
  induction L using Multiset.induction_on with
  | empty => simp [idealProduct]
  | cons a L ih =>
    rw [show idealProduct (a ::ₘ L) = a.1 * idealProduct L by simp [idealProduct],
      map_mul, ih, prime_norm p a, Multiset.card_cons, Nat.mul_add, Nat.mul_one, pow_add, mul_comm]

private theorem recover_factors (L : Multiset (primesAbove p)) :
    normalizedFactors (idealProduct L) = L.map Subtype.val := by
  apply normalizedFactors_prod_of_prime
  intro P hP
  obtain ⟨Q, _, rfl⟩ := Multiset.mem_map.mp hP
  have pn : (span {(p:ℤ)}) ≠ ⊥ := by simpa using (show (p:ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero)
  exact (Ideal.prime_iff_isPrime (Ideal.ne_bot_of_mem_primesOver pn Q.2)).mpr Q.2.1

private theorem product_injective : Function.Injective (idealProduct (p:=p)) := by
  intro L M h
  apply Multiset.map_injective (f := Subtype.val) Subtype.val_injective
  rw [←recover_factors L, ←recover_factors M, h]

private theorem decompose {k : ℕ} (I : normFiber E (p^k)) :
    ∃ L : Multiset (primesAbove p), idealProduct L = I.1 ∧ degree p * L.card = k := by
  have nonzero : I.1 ≠ ⊥ := by
    intro h
    have eq := I.2
    rw [h, absNorm_bot] at eq
    exact (pow_ne_zero k hp.out.ne_zero) eq.symm
  let factors := normalizedFactors I.1
  have lies (P : {P // P ∈ factors}) : P.1 ∈ primesAbove p := by
    obtain ⟨prime, le⟩ := (Ideal.mem_normalizedFactors_iff nonzero).mp P.2
    refine ⟨prime, (Ideal.liesOver_span_iff prime.ne_top (Nat.prime_iff_prime_int.mp hp.out)).mpr ?_⟩
    have powmem := I.1.absNorm_mem
    rw [I.2, Nat.cast_pow] at powmem
    simpa using prime.mem_of_pow_mem k (le powmem)
  let L := factors.attach.map (fun P => (⟨P.1,lies P⟩ : primesAbove p))
  have projected : L.map Subtype.val = factors := by
    rw [show L.map Subtype.val = factors.attach.map Subtype.val by simp [L, Multiset.map_map]]
    exact Multiset.attach_map_val _
  have product : idealProduct L = I.1 := by
    rw [idealProduct, projected]
    exact Ideal.prod_normalizedFactors_eq_self nonzero
  exact ⟨L, product, Nat.pow_right_injective hp.out.one_lt
    ((norm_product L).symm.trans ((congrArg Ideal.absNorm product).trans I.2))⟩

private theorem fiber_card (t : ℕ) :
    Nat.card (normFiber E (p^(degree p*t))) = Nat.card (Sym (primesAbove p) t) := by
  let f (L : Sym (primesAbove p) t) : normFiber E (p^(degree p*t)) :=
    ⟨idealProduct L.1, (norm_product L.1).trans (by rw [L.2])⟩
  apply (Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)).symm
  · intro a b eq
    exact Sym.ext (product_injective (congrArg Subtype.val eq))
  · intro I
    obtain ⟨L, eq, size⟩ := decompose I
    exact ⟨⟨L,Nat.mul_left_cancel degree_pos size⟩,Subtype.ext eq⟩

/-- The binomial coefficient determined by the number and residue degree
of the primes above p. -/
def localCoefficient (p k : ℕ) : ℕ :=
  if degree p ∣ k then
    (384 / (ramification p * degree p) + k / degree p - 1).choose (k / degree p)
  else 0

/-- Coefficient of a prime power in the actual ideal-counting series.
When the residue degree divides k, the ideals correspond to multisets
of k/f primes above p. -/
theorem prime_power_count (p k : ℕ) [Fact p.Prime] :
    Nat.card (normFiber E (p^k)) = localCoefficient p k := by
  unfold localCoefficient
  split_ifs with h
  · rw [←Nat.mul_div_cancel' h, fiber_card (k / degree p)]
    rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Set.fintypeCard_eq_ncard, prime_count]
    simp [Nat.mul_div_cancel_left _ (degree_pos (p:=p))]
  · have : IsEmpty (normFiber E (p^k)) := ⟨fun I => by
      obtain ⟨L, _, size⟩ := decompose I
      exact h ⟨L.card,size.symm⟩⟩
    exact Nat.card_of_isEmpty


/-- The local identity in a free complex parameter. All characters have
level 485 on the index set and are evaluated at their primitive conductor. -/
theorem primitive_polynomial (p : ℕ) [hp : Fact p.Prime] (T : ℂ) :
    (∏ χ : DirichletCharacter ℂ 485, (1-χ.primitiveCharacter (p : ZMod χ.conductor)*T)) =
      (1-T^(degree p)) ^ (384/(ramification p*degree p)) := by
  by_cases h5 : p=5
  · subst p
    have ord : orderOf ((5 : ℕ) : ZMod 97) = 96 := by simpa only [Nat.cast_ofNat] using order_five
    rw [remove_ramified_prime (q:=97) (by decide) (by decide),
      all_character_factor ((ZMod.isUnit_iff_coprime 5 97).mpr (by decide)), ord]
    norm_num [degree,ramification,show Nat.totient 97=96 by decide]
  by_cases h97 : p=97
  · subst p
    have ord : orderOf ((97 : ℕ) : ZMod 5) = 4 := by simpa only [Nat.cast_ofNat] using order_ninety_seven
    rw [remove_ramified_prime (q:=5) (by decide) (by decide),
      all_character_factor ((ZMod.isUnit_iff_coprime 97 5).mpr (by decide)), ord]
    norm_num [degree,ramification,show Nat.totient 5=4 by decide]
  have cop : p.Coprime 485 := hp.out.coprime_iff_not_dvd.mpr fun h => by
    rcases hp.out.dvd_mul.mp (show p ∣ 5*97 from h) with h|h
    · exact h5 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp h)
    · exact h97 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp h)
  simp_rw [primitive_value _ cop]
  rw [all_character_factor ((ZMod.isUnit_iff_coprime ..).mpr cop)]
  simp [degree,ramification,h5,h97,show Nat.totient 485=384 by decide]

abbrev Character := DirichletCharacter ℂ 485

private local instance (χ : Character) : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

private def primeSeries (p : ℕ) (f : ArithmeticFunction ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun k => f (p^k))

private theorem primeSeries_mul {p : ℕ} (hp : p.Prime) (f g : ArithmeticFunction ℂ) :
    primeSeries p (f*g) = primeSeries p f * primeSeries p g := by
  ext k
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [primeSeries, PowerSeries.coeff_mk, ArithmeticFunction.mul_apply]
  rw [Nat.sum_divisorsAntidiagonal (fun i j => f i * g j), Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro i hi
  rw [Nat.pow_div (by simpa only [mem_range, Nat.lt_succ_iff] using hi) hp.pos]

private theorem primeSeries_one {p : ℕ} (hp : p.Prime) :
    primeSeries p 1 = 1 := by
  ext k
  cases k with
  | zero => simp [primeSeries, PowerSeries.coeff_one]
  | succ k => simp [primeSeries, ArithmeticFunction.one_apply,
      PowerSeries.coeff_one, hp.ne_one]

private def arith (χ : Character) : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun n : ℕ => χ.primitiveCharacter n)

private def convolution : ArithmeticFunction ℂ := ∏ χ : Character, arith χ

private theorem convolution_multiplicative : convolution.IsMultiplicative := by
  suffices ∀ s : Finset Character, (∏ χ ∈ s, arith χ).IsMultiplicative from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (isMultiplicative_toArithmeticFunction a.primitiveCharacter).mul ih

private theorem primeSeries_arith {p : ℕ} (hp : p.Prime) (χ : Character) :
    primeSeries p (arith χ) = PowerSeries.rescale (χ.primitiveCharacter p) (PowerSeries.mk 1) := by
  ext k
  rw [primeSeries, PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
  simp [arith, toArithmeticFunction, hp.ne_zero]

private theorem product_inverse {p : ℕ} (hp : p.Prime) (s : Finset Character) :
    primeSeries p (∏ χ ∈ s, arith χ) *
      (∏ χ ∈ s, (1 - PowerSeries.C (χ.primitiveCharacter p) * PowerSeries.X)) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [primeSeries_one hp]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, primeSeries_mul hp, mul_mul_mul_comm, ih, mul_one,
      primeSeries_arith hp]
    have geom := congrArg (PowerSeries.rescale (a.primitiveCharacter p))
      (PowerSeries.mk_one_mul_one_sub_eq_one ℂ)
    simpa only [map_mul,map_sub,map_one,PowerSeries.rescale_X] using geom

private theorem denominator_series (p : ℕ) [Fact p.Prime] :
    (∏ χ : Character, (1-PowerSeries.C (χ.primitiveCharacter p)*PowerSeries.X)) =
      (1-PowerSeries.X^(degree p) : PowerSeries ℂ)^(384/(ramification p * degree p)) := by
  have poly : (∏ χ : Character, (1-Polynomial.C (χ.primitiveCharacter p)*Polynomial.X)) =
      (1-Polynomial.X^(degree p) : Polynomial ℂ)^(384/(ramification p * degree p)) := by
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_prod]
    simpa using primitive_polynomial p x
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R:=ℂ)) poly
  simpa only [map_prod,map_sub,map_mul,map_one,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C,Polynomial.coe_X] using h

private theorem local_counts (p k : ℕ) (hp : p.Prime) :
    convolution (p^k) = (localCoefficient p k : ℂ) := by
  have : Fact p.Prime := ⟨hp⟩
  let f := degree p
  let g := 384/(ramification p * degree p)
  have gpos : 0 < g := by
    rw [show g = (primesAbove p).ncard from (prime_count p).symm]
    exact Set.ncard_pos (Algebra.QuasiFinite.finite_primesOver _)
      |>.mpr (Set.nonempty_coe_sort.mp (Ideal.nonempty_primesOver (S:=O) _))
  have fn : f ≠ 0 := by
    intro zero
    have : degree p = 0 := zero
    simp [g, this] at gpos
  let expand := PowerSeries.expand (R:=ℂ) f fn
  let B := expand (PowerSeries.invOneSubPow ℂ g).val
  let D : PowerSeries ℂ := (1-PowerSeries.X^f)^g
  have inverse : primeSeries p convolution * D = 1 := by
    simpa only [convolution, denominator_series, D, f, g] using product_inverse hp univ
  have binomial : D*B = 1 := by
    have h := congrArg expand (PowerSeries.invOneSubPow ℂ g).inv_val
    rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at h
    simpa only [map_mul,map_pow,map_sub,map_one,expand,PowerSeries.expand_X,B,D] using h
  have same : primeSeries p convolution = B := by
    calc
      _ = primeSeries p convolution * (D*B) := by rw [binomial,mul_one]
      _ = B := by rw [←mul_assoc,inverse,one_mul]
  have coeff := congrArg (PowerSeries.coeff k) same
  rw [show PowerSeries.coeff k (primeSeries p convolution) = convolution (p^k) from
    PowerSeries.coeff_mk ..] at coeff
  rw [coeff]
  simp only [B, expand, PowerSeries.coeff_expand,
    PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℂ g gpos, PowerSeries.coeff_mk,
    localCoefficient]
  change (if f ∣ k then (((g-1+k/f).choose (g-1) : ℕ) : ℂ) else 0) =
    ((if f ∣ k then (g+k/f-1).choose (k/f) else 0 : ℕ):ℂ)
  split_ifs <;> norm_num
  have adjust (a b : ℕ) (ha : 0<a) : a-1+b = a+b-1 := by omega
  rw [Nat.choose_symm_add, adjust g _ gpos]

private theorem character_hasSum (χ : Character) {s : ℂ} (hs : 1<s.re) :
    LSeriesHasSum (arith χ) s (LFunction χ.primitiveCharacter s) := by
  have eq {n : ℕ} (hn : n ≠ 0) : χ.primitiveCharacter n = arith χ n :=
    χ.primitiveCharacter.apply_eq_toArithmeticFunction_apply hn
  have summable := (LSeriesSummable_congr s eq).mp
    (χ.primitiveCharacter.LSeriesSummable_of_one_lt_re hs)
  rw [LFunction_eq_LSeries _ hs, LSeries_congr eq s]
  exact summable.LSeriesHasSum

/-- The actual ideal-counting Dedekind series factors into the 384
primitive Dirichlet L-functions on the half-plane of absolute convergence. -/
theorem zeta_factorization {s : ℂ} (hs : 1<s.re) :
    dedekindZeta E s = ∏ χ : Character,
      @LFunction χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s := by
  have identify := zeta_eq_of_prime_powers E convolution convolution_multiplicative
    (fun p k hp => by
      let : Fact p.Prime := ⟨hp⟩
      rw [prime_power_count, local_counts p k hp]) s
  rw [identify]
  suffices ∀ t : Finset Character, LSeriesHasSum (∏ χ ∈ t, arith χ : ArithmeticFunction ℂ) s
      (∏ χ ∈ t, LFunction χ.primitiveCharacter s) from (this univ).LSeries_eq
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [prod_empty, ArithmeticFunction.one_eq_delta]
    change HasSum (LSeries.term LSeries.delta s) 1
    exact (hasSum_ite_eq (1:ℕ) (1:ℂ)).congr_fun (LSeries.term_delta s)
  | insert a t ht ih =>
    simp only [prod_insert ht]
    exact ArithmeticFunction.LSeriesHasSum_mul (character_hasSum a hs) ih


open Filter Set

/-- Evaluate the representative at its own primitive conductor. -/
def primitiveL (χ : Character) (s : ℂ) : ℂ :=
  @LFunction χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s

private theorem trivial_factor (s : ℂ) : primitiveL 1 s = riemannZeta s := by
  have at_one (N : ℕ) [NeZero N] (ψ : DirichletCharacter ℂ N) (h : N = 1) :
      LFunction ψ s = riemannZeta s := by
    subst N
    rw [LFunction_modOne_eq]
  exact @at_one _ ⟨(1 : Character).conductor_ne_zero⟩ _ conductor_one

private theorem nontrivial_continuous (χ : Character) (h : χ ≠ 1) :
    ContinuousAt (primitiveL χ) 1 := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have prim : χ.primitiveCharacter ≠ 1 := by
    intro eq
    exact h (by rw [←χ.changeLevel_primitiveCharacter, eq, map_one])
  exact (differentiableAt_LFunction _ 1 (.inr prim)).continuousAt

def nontrivialProduct (s : ℂ) : ℂ :=
  ∏ χ ∈ univ.erase (1 : Character), primitiveL χ s

/-- The pole comes entirely from the unique conductor-one factor. -/
theorem residue_product : (dedekindZeta_residue E : ℂ) = nontrivialProduct 1 := by
  have real_limit : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝 (1:ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  have above : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  have punctured : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝[≠] (1:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨real_limit, above.mono ?_⟩
    intro s hs
    simpa using hs.ne'
  have regular : ContinuousAt nontrivialProduct 1 :=
    tendsto_finsetProd _ fun χ h => nontrivial_continuous χ (mem_erase.mp h).1
  have limit := (riemannZeta_residue_one.comp punctured).mul (regular.tendsto.comp real_limit)
  apply tendsto_nhds_unique (tendsto_sub_one_mul_dedekindZeta_nhdsGT E)
  rw [←one_mul (nontrivialProduct 1)]
  refine limit.congr' (above.mono ?_)
  intro s hs
  change ((s:ℂ)-1) * riemannZeta s * nontrivialProduct s =
    ((s:ℂ)-1) * dedekindZeta E s
  rw [zeta_factorization (by simpa using hs), mul_assoc]
  change _ = _ * ∏ χ : Character, primitiveL χ s
  rw [←mul_prod_erase univ (fun χ : Character => primitiveL χ s) (mem_univ 1), trivial_factor]
  rfl

theorem residue_magnitude : dedekindZeta_residue E =
    ∏ χ ∈ univ.erase (1 : Character), ‖primitiveL χ 1‖ := by
  have eq := congrArg norm residue_product
  simpa [nontrivialProduct, norm_prod, Real.norm_eq_abs,
    abs_of_pos (dedekindZeta_residue_pos E)] using eq


/-- Standard field constants for the same field used in the ideal-class test. -/
theorem field_data : InfinitePlace.nrRealPlaces E = 0 ∧ InfinitePlace.nrComplexPlaces E = 192 ∧
    NumberField.Units.torsionOrder E = 970 ∧ (discr E).natAbs = 5^288 * 97^380 := by
  refine ⟨IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero E (by decide : 2 < 485),
    (IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 485 E).trans (by decide),
    (IsCyclotomicExtension.Rat.torsionOrder_eq (n := 485) (K := E)).trans (by decide), ?_⟩
  exact (IsCyclotomicExtension.Rat.natAbs_discr 485 E).trans (by decide +kernel)

/-- The finite L-value product needed for the unconditionally verified
class-number/index reduction. Its right side uses the actual unit regulator. -/
def expectedProduct : ℝ :=
  (2 * Real.pi)^192 * NumberField.Units.regulator E * (multiplier * orbitUnits.index : ℕ) /
    (970 * Real.sqrt (5^288 * 97^380))

theorem criterion_of_primitive_product
    (values : (∏ χ ∈ univ.erase (1 : Character), ‖primitiveL χ 1‖) = expectedProduct) :
    NoInvertedFiveClasses := by
  obtain ⟨realPlaces, complexPlaces, roots, discriminant⟩ := field_data
  have absDisc : |(discr E : ℝ)| = (5 : ℝ)^288 * 97^380 := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast discriminant
  have residue := residue_magnitude.trans values
  rw [dedekindZeta_residue_def, realPlaces, complexPlaces, roots, absDisc, expectedProduct] at residue
  simp only [pow_zero, one_mul] at residue
  apply criterion_of_index_formula
  have rpos := NumberField.Units.regulator_pos E
  have denom : (970 : ℝ) * Real.sqrt (5^288 * 97^380) ≠ 0 := by positivity
  have eq : (classNumber E : ℝ) = ((multiplier * orbitUnits.index : ℕ) : ℝ) := by
    apply mul_left_cancel₀ (show (2 * Real.pi)^192 * NumberField.Units.regulator E ≠ 0 by positivity)
    exact (div_left_inj₀ denom).mp residue
  exact_mod_cast eq

end
end Proofs.Beal.NinetySevenZetaResidue
