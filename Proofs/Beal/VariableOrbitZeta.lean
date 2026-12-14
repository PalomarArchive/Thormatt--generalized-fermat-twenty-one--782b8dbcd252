module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Proofs.Beal.SeventeenIdealCount
public import Proofs.Beal.SeventeenCharacterEulerFactors
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

/-! # Dedekind zeta at squarefree cyclotomic level

Every ramified prime has exponent one in the level. We remove it
from the character factors and identify the resulting local degree
with the residue degree of every prime in the cyclotomic extension.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitZeta

open Ideal NumberField UniqueFactorizationMonoid Finset DirichletCharacter
open SeventeenIdealCount
open SeventeenCharacterEulerFactors (primitive_value all_character_factor remove_ramified_prime)
open scoped Classical PowerSeries Topology
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

abbrev Character (N : ℕ) := DirichletCharacter ℂ N

/-- Each character contributes its own primitive L-function. -/
def primitiveL {N : ℕ} [NeZero N] (χ : Character N) (s : ℂ) : ℂ :=
  @LFunction χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s

abbrev E (N : ℕ) [NeZero N] := CyclotomicField N ℚ
abbrev O (N : ℕ) [NeZero N] := 𝓞 (E N)

variable (N : ℕ) [NeZero N]
scoped instance cyclo : IsCyclotomicExtension {N} ℚ (E N) :=
  CyclotomicField.isCyclotomicExtension N ℚ
private local instance galois : IsGalois ℚ (E N) := IsCyclotomicExtension.isGalois {N} ℚ (E N)

abbrev primesAbove (p : ℕ) := (span {(p:ℤ)}).primesOver (O N)
local instance overFintype (p : ℕ) : Fintype (primesAbove N p) :=
  (Algebra.QuasiFinite.finite_primesOver _).fintype

abbrev degree (p : ℕ) := (span {(p:ℤ)}).inertiaDegIn (O N)
abbrev ramification (p : ℕ) := (span {(p:ℤ)}).ramificationIdxIn (O N)

theorem prime_count (p : ℕ) [Fact p.Prime] :
    (primesAbove N p).ncard * (ramification N p * degree N p) = N.totient := by
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (span {(p:ℤ)}) (O N) Gal((E N)/ℚ)
  rw [IsGalois.card_aut_eq_finrank, IsCyclotomicExtension.Rat.finrank N (E N)] at h
  exact h

theorem prime_norm (p : ℕ) [Fact p.Prime] (P : primesAbove N p) :
    Ideal.absNorm P.1 = p ^ degree N p := by
  have := P.2.1
  have := P.2.2
  rw [←Ideal.pow_inertiaDeg p P.1,
    ←Ideal.inertiaDegIn_eq_inertiaDeg (span {(p:ℤ)}) P.1 Gal((E N)/ℚ)]

variable {N} {p : ℕ} [hp : Fact p.Prime]

private theorem degree_pos : 0 < degree N p :=
  Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal((E N)/ℚ))

private def idealProduct (L : Multiset (primesAbove N p)) : Ideal (O N) :=
  (L.map Subtype.val).prod

private theorem norm_product (L : Multiset (primesAbove N p)) :
    (idealProduct L).absNorm = p ^ (degree N p * L.card) := by
  induction L using Multiset.induction_on with
  | empty => simp [idealProduct]
  | cons a L ih =>
    rw [show idealProduct (a ::ₘ L) = a.1 * idealProduct L by simp [idealProduct],
      map_mul, ih, prime_norm N p a, Multiset.card_cons, Nat.mul_add, Nat.mul_one, pow_add, mul_comm]

private theorem recover_factors (L : Multiset (primesAbove N p)) :
    normalizedFactors (idealProduct L) = L.map Subtype.val := by
  apply normalizedFactors_prod_of_prime
  intro P hP
  obtain ⟨Q, _, rfl⟩ := Multiset.mem_map.mp hP
  have pn : (span {(p:ℤ)}) ≠ ⊥ := by simpa using (show (p:ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero)
  exact (Ideal.prime_iff_isPrime (Ideal.ne_bot_of_mem_primesOver pn Q.2)).mpr Q.2.1

private theorem product_injective : Function.Injective (idealProduct (N:=N) (p:=p)) := by
  intro L M h
  apply Multiset.map_injective (f := Subtype.val) Subtype.val_injective
  rw [←recover_factors L, ←recover_factors M, h]

private theorem decompose {k : ℕ} (I : normFiber (E N) (p^k)) :
    ∃ L : Multiset (primesAbove N p), idealProduct L = I.1 ∧ degree N p * L.card = k := by
  have nonzero : I.1 ≠ ⊥ := by
    intro h
    have eq := I.2
    rw [h, absNorm_bot] at eq
    exact (pow_ne_zero k hp.out.ne_zero) eq.symm
  let factors := normalizedFactors I.1
  have lies (P : {P // P ∈ factors}) : P.1 ∈ primesAbove N p := by
    obtain ⟨prime, le⟩ := (Ideal.mem_normalizedFactors_iff nonzero).mp P.2
    refine ⟨prime, (Ideal.liesOver_span_iff prime.ne_top (Nat.prime_iff_prime_int.mp hp.out)).mpr ?_⟩
    have powmem := I.1.absNorm_mem
    rw [I.2, Nat.cast_pow] at powmem
    simpa using prime.mem_of_pow_mem k (le powmem)
  let L := factors.attach.map (fun P => (⟨P.1,lies P⟩ : primesAbove N p))
  have projected : L.map Subtype.val = factors := by
    rw [show L.map Subtype.val = factors.attach.map Subtype.val by simp [L, Multiset.map_map]]
    exact Multiset.attach_map_val _
  have product : idealProduct L = I.1 := by
    rw [idealProduct, projected]
    exact Ideal.prod_normalizedFactors_eq_self nonzero
  exact ⟨L, product, Nat.pow_right_injective hp.out.one_lt
    ((norm_product L).symm.trans ((congrArg Ideal.absNorm product).trans I.2))⟩

private theorem fiber_card (t : ℕ) :
    Nat.card (normFiber (E N) (p^(degree N p*t))) = Nat.card (Sym (primesAbove N p) t) := by
  let f (L : Sym (primesAbove N p) t) : normFiber (E N) (p^(degree N p*t)) :=
    ⟨idealProduct L.1, (norm_product L.1).trans (by rw [L.2])⟩
  apply (Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)).symm
  · intro a b eq
    exact Sym.ext (product_injective (congrArg Subtype.val eq))
  · intro I
    obtain ⟨L, eq, size⟩ := decompose I
    exact ⟨⟨L,Nat.mul_left_cancel degree_pos size⟩,Subtype.ext eq⟩

/-- The binomial coefficient determined by the number and residue degree
of the primes above p. -/
def localCoefficient (N : ℕ) [NeZero N] (p k : ℕ) : ℕ :=
  if degree N p ∣ k then
    ((primesAbove N p).ncard + k / degree N p - 1).choose (k / degree N p)
  else 0

/-- Coefficient of a prime power in the actual ideal-counting series.
When the residue degree divides k, the ideals correspond to multisets
of k/f primes above p. -/
theorem prime_power_count (p k : ℕ) [Fact p.Prime] :
    Nat.card (normFiber (E N) (p^k)) = localCoefficient N p k := by
  unfold localCoefficient
  split_ifs with h
  · rw [←Nat.mul_div_cancel' h, fiber_card (N:=N) (k / degree N p)]
    rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Set.fintypeCard_eq_ncard]
    simp [Nat.mul_div_cancel_left _ (degree_pos (N:=N) (p:=p))]
  · have : IsEmpty (normFiber (E N) (p^k)) := ⟨fun I => by
      obtain ⟨L, _, size⟩ := decompose I
      exact h ⟨L.card,size.symm⟩⟩
    exact Nat.card_of_isEmpty

variable (hsq : Squarefree N)
include hsq in
theorem primitive_polynomial (p : ℕ) [hp : Fact p.Prime] (T : ℂ) :
    (∏ χ : Character N, (1-χ.primitiveCharacter (p : ZMod χ.conductor)*T)) =
      (1-T^(degree N p)) ^ (primesAbove N p).ncard := by
  have count := prime_count N p
  have pos := degree_pos (N:=N) (p:=p)
  by_cases dv : p ∣ N
  · obtain ⟨m,eq⟩ := dv
    have cop : p.Coprime m := Nat.coprime_of_squarefree_mul (eq ▸ hsq)
    let : NeZero m := ⟨fun e => NeZero.ne N (by rw [eq,e,mul_zero])⟩
    have exp : N=p^(0+1)*m := by simpa using eq
    have nd := hp.out.coprime_iff_not_dvd.mp cop
    have hd : degree N p = orderOf (p : ZMod m) :=
      IsCyclotomicExtension.Rat.inertiaDegIn_eq N (E N) exp nd
    have hr : ramification N p = p - 1 := by
      simpa only [pow_zero, one_mul] using
        IsCyclotomicExtension.Rat.ramificationIdxIn_eq N (E N) exp nd
    have tv : N.totient = (p-1)*m.totient := by
      rw [eq,Nat.totient_mul cop,Nat.totient_prime hp.out]
    rw [hr,tv,mul_left_comm] at count
    have size : (primesAbove N p).ncard = m.totient / degree N p :=
      Nat.eq_div_of_mul_eq_right pos.ne' ((mul_comm ..).trans
        (Nat.eq_of_mul_eq_mul_left (by have := hp.out.one_lt; omega) count))
    rw [remove_ramified_prime eq cop,
      all_character_factor ((ZMod.isUnit_iff_coprime p m).mpr cop),size,hd]
  have cop := hp.out.coprime_iff_not_dvd.mpr dv
  have hd : degree N p = orderOf (p : ZMod N) :=
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p (E N) dv
  have hr : ramification N p = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p (E N) dv
  rw [hr,one_mul] at count
  have size : (primesAbove N p).ncard = N.totient / degree N p :=
    Nat.eq_div_of_mul_eq_right pos.ne' ((mul_comm ..).trans count)
  simp_rw [primitive_value _ cop]
  rw [all_character_factor ((ZMod.isUnit_iff_coprime ..).mpr cop),size,hd]

private local instance (χ : Character N) : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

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

private def arith (χ : Character N) : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun n : ℕ => χ.primitiveCharacter n)

private def convolution (N : ℕ) [NeZero N] : ArithmeticFunction ℂ := ∏ χ : Character N, arith χ

private theorem convolution_multiplicative : (convolution N).IsMultiplicative := by
  suffices ∀ s : Finset (Character N), (∏ χ ∈ s, arith χ).IsMultiplicative from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (isMultiplicative_toArithmeticFunction a.primitiveCharacter).mul ih

omit [NeZero N] in
private theorem primeSeries_arith {p : ℕ} (hp : p.Prime) (χ : Character N) :
    primeSeries p (arith χ) = PowerSeries.rescale (χ.primitiveCharacter p) (PowerSeries.mk 1) := by
  ext k
  rw [primeSeries, PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
  simp [arith, toArithmeticFunction, hp.ne_zero]

omit [NeZero N] in
private theorem product_inverse {p : ℕ} (hp : p.Prime) (s : Finset (Character N)) :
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

include hsq in
private theorem denominator_series (p : ℕ) [Fact p.Prime] :
    (∏ χ : Character N, (1-PowerSeries.C (χ.primitiveCharacter p)*PowerSeries.X)) =
      (1-PowerSeries.X^(degree N p) : PowerSeries ℂ)^((primesAbove N p).ncard) := by
  have poly : (∏ χ : Character N, (1-Polynomial.C (χ.primitiveCharacter p)*Polynomial.X)) =
      (1-Polynomial.X^(degree N p) : Polynomial ℂ)^((primesAbove N p).ncard) := by
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_prod]
    simpa using primitive_polynomial hsq p x
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R:=ℂ)) poly
  simpa only [map_prod,map_sub,map_mul,map_one,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C,Polynomial.coe_X] using h

include hsq in
private theorem local_counts (p k : ℕ) (hp : p.Prime) :
    (convolution N) (p^k) = (localCoefficient N p k : ℂ) := by
  have : Fact p.Prime := ⟨hp⟩
  let f := degree N p
  let g := (primesAbove N p).ncard
  have gpos : 0 < g := by
    exact Set.ncard_pos (Algebra.QuasiFinite.finite_primesOver _)
      |>.mpr (Set.nonempty_coe_sort.mp (Ideal.nonempty_primesOver (S:=O N) _))
  have fn : f ≠ 0 := (degree_pos (N:=N) (p:=p)).ne'
  let expand := PowerSeries.expand (R:=ℂ) f fn
  let B := expand (PowerSeries.invOneSubPow ℂ g).val
  let D : PowerSeries ℂ := (1-PowerSeries.X^f)^g
  have inverse : primeSeries p (convolution N) * D = 1 := by
    simpa only [convolution, denominator_series hsq, D, f, g] using product_inverse (N:=N) hp univ
  have binomial : D*B = 1 := by
    have h := congrArg expand (PowerSeries.invOneSubPow ℂ g).inv_val
    rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at h
    simpa only [map_mul,map_pow,map_sub,map_one,expand,PowerSeries.expand_X,B,D] using h
  have same : primeSeries p (convolution N) = B := by
    calc
      _ = primeSeries p (convolution N) * (D*B) := by rw [binomial,mul_one]
      _ = B := by rw [←mul_assoc,inverse,one_mul]
  have coeff := congrArg (PowerSeries.coeff k) same
  rw [show PowerSeries.coeff k (primeSeries p (convolution N)) = (convolution N) (p^k) from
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

private theorem character_hasSum (χ : Character N) {s : ℂ} (hs : 1<s.re) :
    LSeriesHasSum (arith χ) s (LFunction χ.primitiveCharacter s) := by
  have eq {n : ℕ} (hn : n ≠ 0) : χ.primitiveCharacter n = arith χ n :=
    χ.primitiveCharacter.apply_eq_toArithmeticFunction_apply hn
  have summable := (LSeriesSummable_congr s eq).mp
    (χ.primitiveCharacter.LSeriesSummable_of_one_lt_re hs)
  rw [LFunction_eq_LSeries _ hs, LSeries_congr eq s]
  exact summable.LSeriesHasSum

include hsq in
/-- The actual ideal-counting Dedekind series factors into the
primitive Dirichlet L-functions on the half-plane of absolute convergence. -/
theorem zeta_factorization {s : ℂ} (hs : 1<s.re) :
    dedekindZeta (E N) s = ∏ χ : Character N,
      @LFunction χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s := by
  have identify := zeta_eq_of_prime_powers (E N) (convolution N) convolution_multiplicative
    (fun p k hp => by
      let : Fact p.Prime := ⟨hp⟩
      rw [prime_power_count, local_counts hsq p k hp]) s
  rw [identify]
  suffices ∀ t : Finset (Character N), LSeriesHasSum (∏ χ ∈ t, arith χ : ArithmeticFunction ℂ) s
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

private theorem trivial_factor (s : ℂ) : primitiveL (N:=N) 1 s = riemannZeta s := by
  have at_one (N : ℕ) [NeZero N] (ψ : DirichletCharacter ℂ N) (h : N = 1) :
      LFunction ψ s = riemannZeta s := by
    subst N
    rw [LFunction_modOne_eq]
  exact @at_one _ ⟨(1 : Character N).conductor_ne_zero⟩ _ conductor_one

private theorem nontrivial_continuous (χ : Character N) (h : χ ≠ 1) :
    ContinuousAt (primitiveL χ) 1 := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have prim : χ.primitiveCharacter ≠ 1 := by
    intro eq
    exact h (by rw [←χ.changeLevel_primitiveCharacter, eq, map_one])
  exact (differentiableAt_LFunction _ 1 (.inr prim)).continuousAt

def nontrivialProduct (N : ℕ) [NeZero N] (s : ℂ) : ℂ :=
  ∏ χ ∈ univ.erase (1 : Character N), primitiveL χ s

include hsq in
/-- The pole comes entirely from the unique conductor-one factor. -/
theorem residue_product : (dedekindZeta_residue (E N) : ℂ) = (nontrivialProduct N) 1 := by
  have real_limit : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝 (1:ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  have above : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  have punctured : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝[≠] (1:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨real_limit, above.mono ?_⟩
    intro s hs
    simpa using hs.ne'
  have regular : ContinuousAt (nontrivialProduct N) 1 :=
    tendsto_finsetProd _ fun χ h => nontrivial_continuous χ (mem_erase.mp h).1
  have limit := (riemannZeta_residue_one.comp punctured).mul (regular.tendsto.comp real_limit)
  apply tendsto_nhds_unique (tendsto_sub_one_mul_dedekindZeta_nhdsGT (E N))
  rw [←one_mul ((nontrivialProduct N) 1)]
  refine limit.congr' (above.mono ?_)
  intro s hs
  change ((s:ℂ)-1) * riemannZeta s * (nontrivialProduct N) s =
    ((s:ℂ)-1) * dedekindZeta (E N) s
  rw [zeta_factorization hsq (by simpa using hs), mul_assoc]
  change _ = _ * ∏ χ : Character N, primitiveL χ s
  rw [←mul_prod_erase univ (fun χ : Character N => primitiveL χ s) (mem_univ 1), trivial_factor]
  rfl

include hsq in
theorem residue_magnitude : dedekindZeta_residue (E N) =
    ∏ χ ∈ univ.erase (1 : Character N), ‖primitiveL χ 1‖ := by
  have eq := congrArg norm (residue_product hsq)
  simpa [nontrivialProduct, norm_prod, Real.norm_eq_abs,
    abs_of_pos (dedekindZeta_residue_pos (E N))] using eq


#print axioms prime_count
#print axioms prime_norm
#print axioms prime_power_count
#print axioms primitive_polynomial
#print axioms zeta_factorization
#print axioms residue_product
#print axioms residue_magnitude
end
end Proofs.Beal.VariableOrbitZeta
