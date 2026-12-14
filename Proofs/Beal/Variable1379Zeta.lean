module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Proofs.Beal.SeventeenIdealCount
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

public import Proofs.Beal.Variable1379Euler
public import Proofs.Beal.Variable1379Parity
public import Proofs.Beal.Variable1379Factors

/-! # Dedekind residue of the fixed field of degree twenty-four

We count ideals of every prime power norm from splitting in the fixed field,
then identify the full zeta series with the product of the primitive L-series
of the characters trivial on the subgroup of order forty-nine.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Zeta

open Ideal NumberField UniqueFactorizationMonoid Finset DirichletCharacter
open SeventeenIdealCount
open scoped Classical PowerSeries Topology
noncomputable section
set_option maxRecDepth 7500
set_option maxHeartbeats 900000
set_option exponentiation.threshold 512

open Variable1379Field (K Character)
open Variable1379Euler
open Variable1379Parity (primitiveL)
open Variable1379Factors (primitive_polynomial)
open scoped Variable1379Field Variable1379Euler
variable {p : ℕ} [hp : Fact p.Prime]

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

private theorem decompose {k : ℕ} (I : normFiber K (p^k)) :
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
    Nat.card (normFiber K (p^(degree p*t))) = Nat.card (Sym (primesAbove p) t) := by
  let f (L : Sym (primesAbove p) t) : normFiber K (p^(degree p*t)) :=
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
    (24 / (ramification p * degree p) + k / degree p - 1).choose (k / degree p)
  else 0

/-- Coefficient of a prime power in the actual ideal-counting series.
When the residue degree divides k, the ideals correspond to multisets
of k/f primes above p. -/
theorem prime_power_count (p k : ℕ) [Fact p.Prime] :
    Nat.card (normFiber K (p^k)) = localCoefficient p k := by
  unfold localCoefficient
  split_ifs with h
  · rw [←Nat.mul_div_cancel' h, fiber_card (k / degree p)]
    rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Set.fintypeCard_eq_ncard, prime_count]
    simp [Nat.mul_div_cancel_left _ (degree_pos (p:=p))]
  · have : IsEmpty (normFiber K (p^k)) := ⟨fun I => by
      obtain ⟨L, _, size⟩ := decompose I
      exact h ⟨L.card,size.symm⟩⟩
    exact Nat.card_of_isEmpty

private local instance (χ : Character) : NeZero χ.1.conductor := ⟨χ.1.conductor_ne_zero⟩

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
  toArithmeticFunction (fun n : ℕ => χ.1.primitiveCharacter n)

private def convolution : ArithmeticFunction ℂ := ∏ χ : Character, arith χ

private theorem convolution_multiplicative : convolution.IsMultiplicative := by
  suffices ∀ s : Finset Character, (∏ χ ∈ s, arith χ).IsMultiplicative from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (isMultiplicative_toArithmeticFunction a.1.primitiveCharacter).mul ih

private theorem primeSeries_arith {p : ℕ} (hp : p.Prime) (χ : Character) :
    primeSeries p (arith χ) = PowerSeries.rescale (χ.1.primitiveCharacter p) (PowerSeries.mk 1) := by
  ext k
  rw [primeSeries, PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
  simp [arith, toArithmeticFunction, hp.ne_zero]

private theorem product_inverse {p : ℕ} (hp : p.Prime) (s : Finset Character) :
    primeSeries p (∏ χ ∈ s, arith χ) *
      (∏ χ ∈ s, (1 - PowerSeries.C (χ.1.primitiveCharacter p) * PowerSeries.X)) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [primeSeries_one hp]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, primeSeries_mul hp, mul_mul_mul_comm, ih, mul_one,
      primeSeries_arith hp]
    have geom := congrArg (PowerSeries.rescale (a.1.primitiveCharacter p))
      (PowerSeries.mk_one_mul_one_sub_eq_one ℂ)
    simpa only [map_mul,map_sub,map_one,PowerSeries.rescale_X] using geom

private theorem denominator_series (p : ℕ) [Fact p.Prime] :
    (∏ χ : Character, (1-PowerSeries.C (χ.1.primitiveCharacter p)*PowerSeries.X)) =
      (1-PowerSeries.X^(degree p) : PowerSeries ℂ)^(24/(ramification p * degree p)) := by
  have poly : (∏ χ : Character, (1-Polynomial.C (χ.1.primitiveCharacter p)*Polynomial.X)) =
      (1-Polynomial.X^(degree p) : Polynomial ℂ)^(24/(ramification p * degree p)) := by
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
  let g := 24/(ramification p * degree p)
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
    LSeriesHasSum (arith χ) s (LFunction χ.1.primitiveCharacter s) := by
  have eq {n : ℕ} (hn : n ≠ 0) : χ.1.primitiveCharacter n = arith χ n :=
    χ.1.primitiveCharacter.apply_eq_toArithmeticFunction_apply hn
  have summable := (LSeriesSummable_congr s eq).mp
    (χ.1.primitiveCharacter.LSeriesSummable_of_one_lt_re hs)
  rw [LFunction_eq_LSeries _ hs, LSeries_congr eq s]
  exact summable.LSeriesHasSum

/-- The actual ideal-counting Dedekind series factors into the 24
primitive Dirichlet L-functions on the half-plane of absolute convergence. -/
theorem zeta_factorization {s : ℂ} (hs : 1<s.re) :
    dedekindZeta K s = ∏ χ : Character,
      @LFunction χ.1.conductor ⟨χ.1.conductor_ne_zero⟩ χ.1.primitiveCharacter s := by
  have identify := zeta_eq_of_prime_powers K convolution convolution_multiplicative
    (fun p k hp => by
      let : Fact p.Prime := ⟨hp⟩
      rw [prime_power_count, local_counts p k hp]) s
  rw [identify]
  suffices ∀ t : Finset Character, LSeriesHasSum (∏ χ ∈ t, arith χ : ArithmeticFunction ℂ) s
      (∏ χ ∈ t, LFunction χ.1.primitiveCharacter s) from (this univ).LSeries_eq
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

private def trivialChar : Character :=
  ⟨1, MulChar.one_apply (show IsUnit (1198 : ZMod 1379) from Variable1379Field.step.isUnit)⟩

private theorem trivial_factor (s : ℂ) : primitiveL trivialChar s = riemannZeta s := by
  have at_one (N : ℕ) [NeZero N] (ψ : DirichletCharacter ℂ N) (h : N = 1) :
      LFunction ψ s = riemannZeta s := by
    subst N
    rw [LFunction_modOne_eq]
  exact @at_one _ ⟨(1 : DirichletCharacter ℂ 1379).conductor_ne_zero⟩ _ conductor_one

private theorem nontrivial_continuous (χ : Character) (h : χ.1 ≠ 1) :
    ContinuousAt (primitiveL χ) 1 := by
  let : NeZero χ.1.conductor := ⟨χ.1.conductor_ne_zero⟩
  have prim : χ.1.primitiveCharacter ≠ 1 := by
    intro eq
    exact h (by rw [←χ.1.changeLevel_primitiveCharacter, eq, map_one])
  exact (differentiableAt_LFunction _ 1 (.inr prim)).continuousAt

def nontrivialProduct (s : ℂ) : ℂ :=
  ∏ χ ∈ univ.filter (fun χ : Character => χ.1 ≠ 1), primitiveL χ s

/-- The pole comes entirely from the unique conductor-one factor. -/
theorem residue_product : (dedekindZeta_residue K : ℂ) = nontrivialProduct 1 := by
  have real_limit : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝 (1:ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  have above : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  have punctured : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝[≠] (1:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨real_limit, above.mono ?_⟩
    intro s hs
    simpa using hs.ne'
  have regular : ContinuousAt nontrivialProduct 1 :=
    tendsto_finsetProd _ fun χ h => nontrivial_continuous χ (mem_filter.mp h).2
  have limit := (riemannZeta_residue_one.comp punctured).mul (regular.tendsto.comp real_limit)
  apply tendsto_nhds_unique (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  rw [←one_mul (nontrivialProduct 1)]
  refine limit.congr' (above.mono ?_)
  intro s hs
  change ((s:ℂ)-1) * riemannZeta s * nontrivialProduct s =
    ((s:ℂ)-1) * dedekindZeta K s
  rw [zeta_factorization (by simpa using hs), mul_assoc]
  change _ = _ * ∏ χ : Character, primitiveL χ s
  rw [←mul_prod_erase univ (fun χ : Character => primitiveL χ s) (mem_univ trivialChar), trivial_factor]
  have he : univ.erase trivialChar = univ.filter (fun χ : Character => χ.1 ≠ 1) := by
    ext χ
    simp [Subtype.ext_iff, trivialChar]
  rw [he]
  rfl

theorem residue_magnitude : dedekindZeta_residue K =
    ∏ χ ∈ univ.filter (fun χ : Character => χ.1 ≠ 1), ‖primitiveL χ 1‖ := by
  have eq := congrArg norm residue_product
  simpa [nontrivialProduct, norm_prod, Real.norm_eq_abs,
    abs_of_pos (dedekindZeta_residue_pos K)] using eq

#print axioms prime_power_count
#print axioms zeta_factorization
#print axioms residue_product
#print axioms residue_magnitude

end
end Proofs.Beal.Variable1379Zeta
