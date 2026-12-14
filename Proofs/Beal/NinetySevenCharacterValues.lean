module

public import Proofs.Beal.NinetySevenZetaResidue
public import Proofs.Beal.SeventeenLogDistribution
public import Proofs.Beal.SeventeenBernoulliProduct
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

/-! # Primitive character values at conductor 485

The two coordinates record the images of 2 modulo 5 and 5 modulo 97.
They determine the true conductor, including for imprimitive characters.
-/

@[expose] public section
namespace Proofs.Beal.NinetySevenCharacterValues

open Finset DirichletCharacter ZMod NumberField
open NinetySevenZetaResidue (Character primitiveL expectedProduct criterion_of_primitive_product)
open NinetySevenClassBound (multiplier orbitUnits)
open NinetySevenCharacterIdeal (E NoInvertedFiveClasses)
open SeventeenBernoulliProduct (logFive)
open SeventeenLogDistribution (logSum)
open SeventeenParityValues (firstBernoulli even_norm odd_norm)
open scoped Classical ComplexConjugate
noncomputable section
set_option maxRecDepth 6000
set_option exponentiation.threshold 512

abbrev Parameter := Fin 4 × Fin 96

def characterRoot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 96)

theorem root_order : IsPrimitiveRoot characterRoot 96 :=
  Complex.isPrimitiveRoot_exp 96 (by decide)

theorem half_power : characterRoot ^ 48 = -1 := by
  rw [characterRoot, ← Complex.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show (48:ℂ)*(2 * (Real.pi:ℂ) * Complex.I / 96) = (Real.pi:ℂ)*Complex.I by ring]
  exact Complex.exp_pi_mul_I

/-- Discrete logarithms to base 5 on nonzero residues modulo 97. -/
def logNinetySeven (a : ℕ) : ℕ :=
  #[0, 0, 34, 70, 68, 1, 8, 31, 6, 44, 35, 86, 42, 25, 65, 71,
    40, 89, 78, 81, 69, 5, 24, 77, 76, 2, 59, 18, 3, 13, 9, 46,
    74, 60, 27, 32, 16, 91, 19, 95, 7, 85, 39, 4, 58, 45, 15, 84,
    14, 62, 36, 63, 93, 10, 52, 87, 37, 55, 47, 67, 43, 64, 80, 75,
    12, 26, 94, 57, 61, 51, 66, 11, 50, 28, 29, 72, 53, 21, 33, 30,
    41, 88, 23, 17, 73, 90, 38, 83, 92, 54, 79, 56, 49, 20, 22, 82,
    48][a % 97]!

theorem log_correct (a : Fin 97) (ha : a ≠ 0) : 5^(logNinetySeven a.val) % 97 = a.val := by
  exact (show ∀ i : Fin 97, i ≠ 0 → 5^(logNinetySeven i.val) % 97 = i.val by decide) a ha

private theorem gen_decompose (a : ZMod 485) (ha : IsUnit a) :
    a = 292^(logFive a.val) * 296^(logNinetySeven a.val) := by
  have tab : ∀ j : Fin 485, j.val.Coprime 485 →
      (j.val : ZMod 485) = 292^(logFive j.val) * 296^(logNinetySeven j.val) := by decide +kernel
  simpa using tab ⟨a.val,a.val_lt⟩ ((ZMod.isUnit_iff_coprime ..).mp
    (show IsUnit ((a.val : ℕ) : ZMod 485) by rwa [natCast_zmod_val]))

private theorem value_by_generators (χ : Character) {a : ZMod 485} (ha : IsUnit a) :
    χ a = (χ 292)^(logFive a.val) * (χ 296)^(logNinetySeven a.val) := by
  calc
    _ = χ (292^(logFive a.val) * 296^(logNinetySeven a.val)) := congrArg _ (gen_decompose _ ha)
    _ = _ := by rw [map_mul,map_pow,map_pow]

theorem exists_coordinates (χ : Character) : ∃ p : Parameter,
    (characterRoot^24)^p.1.val = χ 292 ∧ characterRoot^p.2.val = χ 296 := by
  let five := (root_order.pow_of_dvd (p:=24) (by decide) (by decide)).eq_pow_of_pow_eq_one
    (show (χ 292)^4=1 by rw [←map_pow,show (292:ZMod 485)^4 = 1 by decide,map_one])
  let ninetySeven := root_order.eq_pow_of_pow_eq_one
    (show (χ 296)^96=1 by rw [←map_pow,show (296:ZMod 485)^96 = 1 by decide,map_one])
  exact ⟨(⟨five.choose,five.choose_spec.1⟩,⟨ninetySeven.choose,ninetySeven.choose_spec.1⟩),
    five.choose_spec.2,ninetySeven.choose_spec.2⟩

def coordinates (χ : Character) : Parameter := (exists_coordinates χ).choose

private theorem coordinates_spec (χ : Character) :
    (characterRoot^24)^(coordinates χ).1.val = χ 292 ∧
    characterRoot^(coordinates χ).2.val = χ 296 :=
  (exists_coordinates χ).choose_spec

theorem coordinates_injective : Function.Injective coordinates := by
  intro χ ψ h
  have a := (coordinates_spec χ).1
  have b := (coordinates_spec χ).2
  rw [h,(coordinates_spec ψ).1] at a
  rw [h,(coordinates_spec ψ).2] at b
  exact MulChar.ext (fun u => by rw [value_by_generators χ u.isUnit,
    value_by_generators ψ u.isUnit,a,b])

/-- Coordinates relative to 2 mod 5 and 5 mod 97, using the same root as the exact finite sums. -/
def parameter : Character ≃ Parameter := Equiv.ofBijective coordinates
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨coordinates_injective,by
    rw [←Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
    decide⟩)

theorem generator_values (χ : Character) :
    (characterRoot^24)^(parameter χ).1.val = χ 292 ∧ characterRoot^(parameter χ).2.val = χ 296 :=
  coordinates_spec χ

def exponent (p : Parameter) (a : ℕ) :=
  (24*p.1.val*logFive a + p.2.val*logNinetySeven a)%96

theorem unit_value (χ : Character) {a : ZMod 485} (ha : IsUnit a) :
    χ a = characterRoot^(exponent (parameter χ) a.val) := by
  rw [value_by_generators χ ha, ←(generator_values χ).1, ←(generator_values χ).2,
    ←pow_mul,←pow_mul,←pow_mul,←pow_add]
  have periodic (n : ℕ) : characterRoot^(n%96) = characterRoot^n := by
    rw [root_order.eq_orderOf,pow_mod_orderOf]
  exact (show characterRoot^(exponent (parameter χ) a.val) = _ by
    unfold exponent
    rw [periodic,Nat.mul_assoc]).symm

private theorem prime_conductor {d : ℕ} (hd : d ∣ 485) (g : ℕ) (hg : g.Coprime 485)
    (hg1 : (g : ZMod d) = 1) (χ : Character)
    (kernel : χ (g : ZMod 485) = 1 → ∀ u : (ZMod 485)ˣ,
      (u:ZMod 485).val ≡ 1 [MOD d] → χ u = 1) :
    χ.conductor ∣ d ↔ χ (g : ZMod 485) = 1 := by
  rw [←mem_conductorSet_iff_conductor_dvd χ hd,mem_conductorSet_iff]
  constructor
  · rintro ⟨dvd,ψ,rfl⟩
    have eq := ψ.changeLevel_eq_cast_of_dvd' dvd hg.isCoprime
    simp only [Int.cast_natCast] at eq
    rw [eq,hg1,map_one]
  · intro trivial
    apply (factorsThrough_iff_ker_unitsMap hd).mpr
    intro u hu
    apply Units.ext
    apply kernel trivial
    have reduced := congrArg (fun v : (ZMod d)ˣ => (v:ZMod d)) (MonoidHom.mem_ker.mp hu)
    change _ = (1 : ZMod d) at reduced
    rw [ZMod.unitsMap_val,ZMod.cast_eq_val] at reduced
    exact (ZMod.natCast_eq_natCast_iff ..).mp (reduced.trans Nat.cast_one.symm)

private theorem small_conductors (χ : Character) :
    (χ.conductor ∣ 5 ↔ χ 296 = 1) ∧ (χ.conductor ∣ 97 ↔ χ 292 = 1) := by
  constructor
  · apply prime_conductor (d:=5) (by decide) 296 (by decide) (by decide)
    intro h u hu
    have zero : logFive (u:ZMod 485).val = 0 := by
      unfold logFive
      rw [show (u:ZMod 485).val % 5 = 1 from hu]
      rfl
    change χ 296 = 1 at h
    rw [value_by_generators χ u.isUnit,zero,h,pow_zero,one_pow,one_mul]
  · apply prime_conductor (d:=97) (by decide) 292 (by decide) (by decide)
    intro h u hu
    have zero : logNinetySeven (u:ZMod 485).val = 0 := by
      unfold logNinetySeven
      rw [show (u:ZMod 485).val % 97 = 1 from hu]
      rfl
    change χ 292 = 1 at h
    rw [value_by_generators χ u.isUnit,zero,h,pow_zero,one_pow,one_mul]

def level (p : Parameter) : ℕ :=
  (if p.1.val = 0 then 1 else 5) * (if p.2.val = 0 then 1 else 97)

/-- The true least conductor is the product of the primes with nontrivial coordinate. -/
theorem conductor_eq (χ : Character) : χ.conductor = level (parameter χ) := by
  have root4 : IsPrimitiveRoot (characterRoot^24) 4 :=
    root_order.pow_of_dvd (by decide : 24 ≠ 0) (by decide)
  have first : χ 292 = 1 ↔ (parameter χ).1.val = 0 := by
    rw [←(generator_values χ).1,←pow_zero (characterRoot^24)]
    exact ⟨root4.pow_inj (parameter χ).1.isLt (by decide),fun eq => congrArg _ eq⟩
  have second : χ 296 = 1 ↔ (parameter χ).2.val = 0 := by
    rw [←(generator_values χ).2,←pow_zero characterRoot]
    exact ⟨root_order.pow_inj (parameter χ).2.isLt (by decide),fun eq => congrArg _ eq⟩
  have a := (small_conductors χ).1.trans second
  have b := (small_conductors χ).2.trans first
  have bound := Nat.le_of_dvd (by decide : 0<485) χ.conductor_dvd_level
  have divisors : ∀ k : Fin 486, k.val ∣ 485 →
      k.val = 1 ∨ k.val = 5 ∨ k.val = 97 ∨ k.val = 485 := by decide
  obtain h|h|h|h := divisors ⟨χ.conductor,by omega⟩ χ.conductor_dvd_level <;>
    change χ.conductor = _ at h <;>
    simp only [level,←a,←b,h] <;> decide

theorem sign_value (χ : Character) :
    χ (-1) = (-1:ℂ)^((parameter χ).1.val+(parameter χ).2.val) := by
  have eq := value_by_generators χ (a:=(-1)) (by simp)
  rw [show logFive (-1:ZMod 485).val = 2 by decide,
      show logNinetySeven (-1:ZMod 485).val = 48 by decide,
      ←(generator_values χ).1,←(generator_values χ).2] at eq
  rw [eq,pow_add,←half_power]
  congr 1 <;> simp only [←pow_mul] <;> congr 1 <;> omega

theorem odd_iff (χ : Character) : χ.Odd ↔ ((parameter χ).1.val+(parameter χ).2.val)%2 = 1 := by
  rw [DirichletCharacter.Odd,sign_value,neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1:ℂ) ≠ 1),
    Nat.odd_iff]

theorem even_iff (χ : Character) : χ.Even ↔ ((parameter χ).1.val+(parameter χ).2.val)%2 = 0 := by
  rw [DirichletCharacter.Even,sign_value,neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℂ) ≠ 1),
    Nat.even_iff]

/-- Product of the actual primitive conductors, including the conductor-one character. -/
theorem conductor_product : (∏ χ : Character, χ.conductor) = 5^288 * 97^380 := by
  calc
    _ = ∏ p : Parameter, level p := Fintype.prod_equiv parameter _ _ conductor_eq
    _ = _ := by decide +kernel


def oddChars := univ.filter (fun χ : Character => χ.Odd)
def evenChars := univ.filter (fun χ : Character => χ ≠ 1 ∧ χ.Even)

def primitiveBernoulli (χ : Character) : ℂ :=
  @firstBernoulli χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter

def primitiveLog (χ : Character) : ℂ :=
  @logSum χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter

theorem odd_count : oddChars.card = 192 := by
  let I := {p : Parameter // (p.1.val + p.2.val) % 2 = 1}
  let equiv : {χ : Character // χ.Odd} ≃ I :=
    parameter.subtypeEquiv (fun χ => odd_iff χ)
  simpa only [oddChars, Fintype.card_subtype] using
    (Fintype.card_congr equiv).trans (show Fintype.card I = 192 by decide +kernel)

theorem partition : Disjoint oddChars evenChars ∧ oddChars ∪ evenChars = univ.erase (1 : Character) := by
  constructor
  · apply disjoint_left.mpr
    intro χ ho he
    exact χ.not_even_and_odd ⟨(mem_filter.mp he).2.2,(mem_filter.mp ho).2⟩
  · ext χ
    simp only [oddChars,evenChars,mem_union,mem_filter,mem_univ,true_and,mem_erase,and_true]
    exact ⟨fun h => h.elim (fun o eq => χ.not_even_and_odd ⟨eq ▸ even_one,o⟩) And.left,
      fun hn => χ.even_or_odd.elim (fun e => Or.inr ⟨hn,e⟩) Or.inl⟩

theorem even_count : evenChars.card = 191 := by
  have sizes := congrArg Finset.card partition.2
  rw [card_union_of_disjoint partition.1, odd_count, card_erase_of_mem (mem_univ _), card_univ,
    ← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity] at sizes
  rw [show Nat.totient 485 = 384 by decide] at sizes
  omega

private theorem log_inverse {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) :
    logSum ψ⁻¹ = conj (logSum ψ) := by
  rw [logSum,logSum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul,Complex.conj_ofReal,←MulChar.star_apply']
  rfl

private theorem bernoulli_inverse {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) :
    firstBernoulli ψ⁻¹ = conj (firstBernoulli ψ) := by
  rw [firstBernoulli,firstBernoulli,map_div₀,map_sum,map_natCast]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [map_mul,map_natCast,←MulChar.star_apply']
  rfl

private theorem primitive_sign (χ : Character) :
    χ.primitiveCharacter (-1) = χ (-1) := by
  simpa only [Int.cast_neg,Int.cast_one] using
    χ.primitiveCharacter_apply_of_isCoprime (a:=(-1:ℤ)) ⟨-1,0,by norm_num⟩

private theorem even_value (χ : Character) (hn : χ ≠ 1) (he : χ.Even) :
    Real.sqrt χ.conductor * ‖primitiveL χ 1‖ = ‖primitiveLog χ‖ := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have parity : χ.primitiveCharacter⁻¹.Even := by
    change χ.primitiveCharacter⁻¹ (-1) = 1
    rw [MulChar.inv_apply_eq_inv',primitive_sign,show χ (-1)=1 from he,inv_one]
  have eq := even_norm (fun eq => hn (eq_one_iff_conductor_eq_one.mpr eq))
    χ.primitiveCharacter_isPrimitive.inv parity
  rw [inv_inv] at eq
  change _ = ‖logSum χ.primitiveCharacter⁻¹‖ at eq
  rw [log_inverse,RCLike.norm_conj] at eq
  exact eq

private theorem odd_value (χ : Character) (ho : χ.Odd) :
    Real.sqrt χ.conductor * ‖primitiveL χ 1‖ = Real.pi * ‖primitiveBernoulli χ‖ := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hn : χ ≠ 1 := fun eq => χ.not_even_and_odd ⟨eq ▸ even_one,ho⟩
  have parity : χ.primitiveCharacter⁻¹.Odd := by
    change χ.primitiveCharacter⁻¹ (-1) = -1
    rw [MulChar.inv_apply_eq_inv',primitive_sign,show χ (-1)= -1 from ho,inv_neg,inv_one]
  have eq := odd_norm (fun eq => hn (eq_one_iff_conductor_eq_one.mpr eq))
    χ.primitiveCharacter_isPrimitive.inv parity
  rw [inv_inv,bernoulli_inverse,RCLike.norm_conj] at eq
  exact eq

private theorem roots_product :
    (∏ χ ∈ univ.erase (1 : Character), Real.sqrt χ.conductor) = Real.sqrt (5^288 * 97^380) := by
  have all : (∏ χ : Character, (χ.conductor:ℝ)) = 5^288 * 97^380 := by exact_mod_cast conductor_product
  have remove := mul_prod_erase univ (fun χ : Character => (χ.conductor:ℝ)) (mem_univ 1)
  simp only [conductor_one,Nat.cast_one,one_mul] at remove
  rw [←Real.sqrt_prod _ (fun _ _ => by positivity),remove,all]


/-- Factor the residue into the odd primitive Bernoulli product and the even
primitive logarithm product. All quantities refer to the actual characters. -/
theorem parity_product :
    Real.sqrt ((5:ℝ)^288 * 97^380) *
        (∏ χ ∈ univ.erase (1:Character), ‖primitiveL χ 1‖) =
      Real.pi^192 * (∏ χ ∈ oddChars, ‖primitiveBernoulli χ‖) *
        (∏ χ ∈ evenChars, ‖primitiveLog χ‖) := by
  let f (χ : Character) := Real.sqrt χ.conductor * ‖primitiveL χ 1‖
  have odds : ∏ χ ∈ oddChars, f χ = Real.pi^192 * ∏ χ ∈ oddChars, ‖primitiveBernoulli χ‖ := by
    rw [←odd_count, ←prod_const, ←prod_mul_distrib]
    exact prod_congr rfl (fun χ h => odd_value χ (mem_filter.mp h).2)
  have evens : ∏ χ ∈ evenChars, f χ = ∏ χ ∈ evenChars, ‖primitiveLog χ‖ :=
    prod_congr rfl (fun χ h => even_value χ (mem_filter.mp h).2.1 (mem_filter.mp h).2.2)
  calc
    _ = ∏ χ ∈ univ.erase (1:Character), f χ := by rw [←roots_product, ←prod_mul_distrib]
    _ = _ := by rw [←partition.2, prod_union partition.1, odds, evens]

/-- These are the two finite product evaluations still needed on the
analytic class-number route. The odd target uses the integer multiplier
from the orbit-index calculation. -/
theorem criterion_of_parity_products
    (odd : (∏ χ ∈ oddChars, ‖primitiveBernoulli χ‖) = 2^192 * (multiplier : ℝ) / 1940)
    (even : (∏ χ ∈ evenChars, ‖primitiveLog χ‖) =
      2 * NumberField.Units.regulator E * (orbitUnits.index : ℝ)) :
    NoInvertedFiveClasses := by
  apply criterion_of_primitive_product
  have eq := parity_product
  rw [odd, even] at eq
  have discrPos : 0 < Real.sqrt ((5:ℝ)^288 * 97^380) := by positivity
  unfold expectedProduct
  push_cast
  apply (eq_div_iff (mul_pos (by norm_num : (0:ℝ)<970) discrPos).ne').mpr
  rw [mul_pow]
  linear_combination 970 * eq

end
end Proofs.Beal.NinetySevenCharacterValues
