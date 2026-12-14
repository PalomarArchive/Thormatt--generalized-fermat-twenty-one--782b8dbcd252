module

public import Proofs.Beal.Variable91Zeta
public import Proofs.Beal.SeventeenLogDistribution
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

/-! # Primitive character values at conductor 91

The two coordinates record the images of 3 modulo 7 and 7 modulo 13.
They determine the true conductor, including for imprimitive characters.
-/

@[expose] public section
namespace Proofs.Beal.Variable91Parity

open Finset DirichletCharacter ZMod NumberField
open Variable91Zeta (Character primitiveL)
open SeventeenLogDistribution (logSum)
open SeventeenParityValues (firstBernoulli even_norm odd_norm)
open scoped Classical ComplexConjugate
noncomputable section
set_option maxRecDepth 6000
set_option exponentiation.threshold 512

abbrev Parameter := Fin 6 × Fin 12

def characterRoot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 12)

theorem root_order : IsPrimitiveRoot characterRoot 12 :=
  Complex.isPrimitiveRoot_exp 12 (by decide)

theorem half_power : characterRoot ^ 6 = -1 := by
  rw [characterRoot, ← Complex.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show (6:ℂ)*(2 * (Real.pi:ℂ) * Complex.I / 12) = (Real.pi:ℂ)*Complex.I by ring]
  exact Complex.exp_pi_mul_I

/-- Discrete logarithms to base 3 on nonzero residues modulo 7. -/
def log7 (a : ℕ) : ℕ := #[0, 0, 2, 1, 4, 5, 3][a % 7]!

/-- Discrete logarithms to base 7 on nonzero residues modulo 13. -/
def log13 (a : ℕ) : ℕ := #[0, 0, 11, 8, 10, 3, 7, 1, 9, 4, 2, 5, 6][a % 13]!

theorem discrete_logs :
    (∀ a : Fin 7, a ≠ 0 → 3^(log7 a.val) % 7 = a.val) ∧
    (∀ a : Fin 13, a ≠ 0 → 7^(log13 a.val) % 13 = a.val) := by decide

private theorem gen_decompose (a : ZMod 91) (ha : IsUnit a) :
    a = 66^(log7 a.val) * 85^(log13 a.val) := by
  have tab : ∀ j : Fin 91, j.val.Coprime 91 →
      (j.val : ZMod 91) = 66^(log7 j.val) * 85^(log13 j.val) := by decide +kernel
  simpa using tab ⟨a.val,a.val_lt⟩ ((ZMod.isUnit_iff_coprime ..).mp
    (show IsUnit ((a.val : ℕ) : ZMod 91) by rwa [natCast_zmod_val]))

private theorem value_by_generators (χ : Character) {a : ZMod 91} (ha : IsUnit a) :
    χ a = (χ 66)^(log7 a.val) * (χ 85)^(log13 a.val) := by
  calc
    _ = χ (66^(log7 a.val) * 85^(log13 a.val)) := congrArg _ (gen_decompose _ ha)
    _ = _ := by rw [map_mul,map_pow,map_pow]

theorem exists_coordinates (χ : Character) : ∃ p : Parameter,
    (characterRoot^2)^p.1.val = χ 66 ∧ (characterRoot^1)^p.2.val = χ 85 := by
  let seven := (root_order.pow_of_dvd (p:=2) (by decide) (by decide)).eq_pow_of_pow_eq_one
    (show (χ 66)^6=1 by rw [←map_pow,show (66:ZMod 91)^6 = 1 by decide,map_one])
  let thirteen := (root_order.pow_of_dvd (p:=1) (by decide) (by decide)).eq_pow_of_pow_eq_one
    (show (χ 85)^12=1 by rw [←map_pow,show (85:ZMod 91)^12 = 1 by decide,map_one])
  exact ⟨(⟨seven.choose,seven.choose_spec.1⟩,⟨thirteen.choose,thirteen.choose_spec.1⟩),
    seven.choose_spec.2,thirteen.choose_spec.2⟩

def coordinates (χ : Character) : Parameter := (exists_coordinates χ).choose

private theorem coordinates_spec (χ : Character) :
    (characterRoot^2)^(coordinates χ).1.val = χ 66 ∧
    (characterRoot^1)^(coordinates χ).2.val = χ 85 :=
  (exists_coordinates χ).choose_spec

theorem coordinates_injective : Function.Injective coordinates := by
  intro χ ψ h
  have a := (coordinates_spec χ).1
  have b := (coordinates_spec χ).2
  rw [h,(coordinates_spec ψ).1] at a
  rw [h,(coordinates_spec ψ).2] at b
  exact MulChar.ext (fun u => by rw [value_by_generators χ u.isUnit,
    value_by_generators ψ u.isUnit,a,b])

/-- Coordinates relative to 3 mod 7 and 7 mod 13, using the same root as the exact finite sums. -/
def parameter : Character ≃ Parameter := Equiv.ofBijective coordinates
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨coordinates_injective,by
    rw [←Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
    decide⟩)

theorem generator_values (χ : Character) :
    (characterRoot^2)^(parameter χ).1.val = χ 66 ∧ (characterRoot^1)^(parameter χ).2.val = χ 85 :=
  coordinates_spec χ

def exponent (p : Parameter) (a : ℕ) :=
  (2*p.1.val*log7 a + 1*p.2.val*log13 a)%12

theorem unit_value (χ : Character) {a : ZMod 91} (ha : IsUnit a) :
    χ a = characterRoot^(exponent (parameter χ) a.val) := by
  rw [value_by_generators χ ha, ←(generator_values χ).1, ←(generator_values χ).2,
    ←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_add]
  have periodic (n : ℕ) : characterRoot^(n%12) = characterRoot^n := by
    rw [root_order.eq_orderOf,pow_mod_orderOf]
  exact (show characterRoot^(exponent (parameter χ) a.val) = _ by
    unfold exponent
    rw [periodic,Nat.mul_assoc,Nat.mul_assoc]).symm

private theorem prime_conductor {d : ℕ} (hd : d ∣ 91) (g : ℕ) (hg : g.Coprime 91)
    (hg1 : (g : ZMod d) = 1) (χ : Character)
    (kernel : χ (g : ZMod 91) = 1 → ∀ u : (ZMod 91)ˣ,
      (u:ZMod 91).val ≡ 1 [MOD d] → χ u = 1) :
    χ.conductor ∣ d ↔ χ (g : ZMod 91) = 1 := by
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
    (χ.conductor ∣ 7 ↔ χ 85 = 1) ∧ (χ.conductor ∣ 13 ↔ χ 66 = 1) := by
  constructor
  · apply prime_conductor (d:=7) (by decide) 85 (by decide) (by decide)
    intro h u hu
    have zero : log7 (u:ZMod 91).val = 0 := by
      unfold log7
      rw [show (u:ZMod 91).val % 7 = 1 from hu]
      rfl
    change χ 85 = 1 at h
    rw [value_by_generators χ u.isUnit,zero,h,pow_zero,one_pow,one_mul]
  · apply prime_conductor (d:=13) (by decide) 66 (by decide) (by decide)
    intro h u hu
    have zero : log13 (u:ZMod 91).val = 0 := by
      unfold log13
      rw [show (u:ZMod 91).val % 13 = 1 from hu]
      rfl
    change χ 66 = 1 at h
    rw [value_by_generators χ u.isUnit,zero,h,pow_zero,one_pow,one_mul]

def level (p : Parameter) : ℕ :=
  (if p.1.val = 0 then 1 else 7) * (if p.2.val = 0 then 1 else 13)

/-- The true least conductor is the product of the primes with nontrivial coordinate. -/
theorem conductor_eq (χ : Character) : χ.conductor = level (parameter χ) := by
  have root6 : IsPrimitiveRoot (characterRoot^2) 6 :=
    root_order.pow_of_dvd (by decide : 2 ≠ 0) (by decide)
  have first : χ 66 = 1 ↔ (parameter χ).1.val = 0 := by
    rw [←(generator_values χ).1,←pow_zero (characterRoot^2)]
    exact ⟨root6.pow_inj (parameter χ).1.isLt (by decide),fun eq => congrArg _ eq⟩
  have root12 : IsPrimitiveRoot (characterRoot^1) 12 :=
    root_order.pow_of_dvd (by decide : 1 ≠ 0) (by decide)
  have second : χ 85 = 1 ↔ (parameter χ).2.val = 0 := by
    rw [←(generator_values χ).2,←pow_zero (characterRoot^1)]
    exact ⟨root12.pow_inj (parameter χ).2.isLt (by decide),fun eq => congrArg _ eq⟩
  have a := (small_conductors χ).1.trans second
  have b := (small_conductors χ).2.trans first
  have bound := Nat.le_of_dvd (by decide : 0<91) χ.conductor_dvd_level
  have divisors : ∀ k : Fin 92, k.val ∣ 91 →
      k.val = 1 ∨ k.val = 7 ∨ k.val = 13 ∨ k.val = 91 := by decide
  obtain h|h|h|h := divisors ⟨χ.conductor,by omega⟩ χ.conductor_dvd_level <;>
    change χ.conductor = _ at h <;>
    simp only [level,←a,←b,h] <;> decide

/-- Lift a residue at a primitive conductor to a unit modulo 91,
filling the unused prime components with one. -/
private def liftArg (useSeven usePrime : Bool) (a : ℕ) : ℕ :=
  (78 * (if useSeven then a else 1) + 14 * (if usePrime then a else 1)) % 91

private theorem lift_table (b c : Bool) (a : Fin 91)
    (cop : a.val.Coprime ((if b then 7 else 1) * (if c then 13 else 1))) :
    (liftArg b c a.val).Coprime 91 ∧
    a.val ≡ liftArg b c a.val [MOD (if b then 7 else 1) * (if c then 13 else 1)] ∧
    (b = true → log7 (liftArg b c a.val) = log7 a.val) ∧
    (c = true → log13 (liftArg b c a.val) = log13 a.val) := by
  revert a b c
  decide +kernel

/-- Evaluation at the actual conductor, including a residue which fails
to be a unit at the larger level 91. -/
theorem primitive_value (χ : Character) {a : ℕ} (ha : a < 91) (hc : a.Coprime χ.conductor) :
    χ.primitiveCharacter (a : ZMod χ.conductor) = characterRoot ^ exponent (parameter χ) a := by
  let p := parameter χ
  let b := decide (p.1.val ≠ 0)
  let c := decide (p.2.val ≠ 0)
  let l := liftArg b c a
  have lev : χ.conductor = (if b then 7 else 1) * (if c then 13 else 1) := by
    simp [conductor_eq, level, b, c, p, ite_not]
  obtain ⟨cop, cong, seven, prime⟩ := lift_table b c ⟨a,ha⟩ (lev ▸ hc)
  have lt : l < 91 := Nat.mod_lt _ (by decide)
  have cast : (a : ZMod χ.conductor) = l :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (lev ▸ cong)
  rw [cast]
  have induced := χ.primitiveCharacter_apply_of_isCoprime cop.isCoprime
  simp only [Int.cast_natCast] at induced
  refine induced.trans ?_
  rw [unit_value χ ((ZMod.isUnit_iff_coprime ..).mpr cop), ZMod.val_natCast_of_lt lt]
  apply congrArg (characterRoot ^ ·)
  change exponent p l = exponent p a
  unfold exponent
  have h₇ : 2*p.1.val*log7 l = 2*p.1.val*log7 a := by
    by_cases h : p.1.val = 0
    · simp [h]
    · rw [show log7 l = _ from seven (by simp [b,h])]
  have h₁₃ : 1*p.2.val*log13 l = 1*p.2.val*log13 a := by
    by_cases h : p.2.val = 0
    · simp [h]
    · rw [show log13 l = _ from prime (by simp [c,h])]
  rw [h₇,h₁₃]

theorem sign_value (χ : Character) :
    χ (-1) = (-1:ℂ)^((parameter χ).1.val+(parameter χ).2.val) := by
  have eq := value_by_generators χ (a:=(-1)) (by simp)
  rw [show log7 (-1:ZMod 91).val = 3 by decide,
      show log13 (-1:ZMod 91).val = 6 by decide,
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
theorem conductor_product : (∏ χ : Character, χ.conductor) = 7^60 * 13^66 := by
  calc
    _ = ∏ p : Parameter, level p := Fintype.prod_equiv parameter _ _ conductor_eq
    _ = _ := by decide +kernel

def oddChars := univ.filter (fun χ : Character => χ.Odd)
def evenChars := univ.filter (fun χ : Character => χ ≠ 1 ∧ χ.Even)

def primitiveBernoulli (χ : Character) : ℂ :=
  @firstBernoulli χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter

def primitiveLog (χ : Character) : ℂ :=
  @logSum χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter

theorem odd_count : oddChars.card = 36 := by
  let I := {p : Parameter // (p.1.val + p.2.val) % 2 = 1}
  let equiv : {χ : Character // χ.Odd} ≃ I :=
    parameter.subtypeEquiv (fun χ => odd_iff χ)
  simpa only [oddChars, Fintype.card_subtype] using
    (Fintype.card_congr equiv).trans (show Fintype.card I = 36 by decide +kernel)

theorem partition : Disjoint oddChars evenChars ∧ oddChars ∪ evenChars = univ.erase (1 : Character) := by
  constructor
  · apply disjoint_left.mpr
    intro χ ho he
    exact χ.not_even_and_odd ⟨(mem_filter.mp he).2.2,(mem_filter.mp ho).2⟩
  · ext χ
    simp only [oddChars,evenChars,mem_union,mem_filter,mem_univ,true_and,mem_erase,and_true]
    exact ⟨fun h => h.elim (fun o eq => χ.not_even_and_odd ⟨eq ▸ even_one,o⟩) And.left,
      fun hn => χ.even_or_odd.elim (fun e => Or.inr ⟨hn,e⟩) Or.inl⟩

theorem even_count : evenChars.card = 35 := by
  have sizes := congrArg Finset.card partition.2
  rw [card_union_of_disjoint partition.1, odd_count, card_erase_of_mem (mem_univ _), card_univ,
    ← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity] at sizes
  rw [show Nat.totient 91 = 72 by decide] at sizes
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
    (∏ χ ∈ univ.erase (1 : Character), Real.sqrt χ.conductor) = Real.sqrt (7^60 * 13^66) := by
  have all : (∏ χ : Character, (χ.conductor:ℝ)) = 7^60 * 13^66 := by exact_mod_cast conductor_product
  have remove := mul_prod_erase univ (fun χ : Character => (χ.conductor:ℝ)) (mem_univ 1)
  simp only [conductor_one,Nat.cast_one,one_mul] at remove
  rw [←Real.sqrt_prod _ (fun _ _ => by positivity),remove,all]

/-- Factor the residue into the odd primitive Bernoulli product and the even
primitive logarithm product. All quantities refer to the actual characters. -/
theorem parity_product :
    Real.sqrt ((7:ℝ)^60 * 13^66) *
        (∏ χ ∈ univ.erase (1:Character), ‖primitiveL χ 1‖) =
      Real.pi^36 * (∏ χ ∈ oddChars, ‖primitiveBernoulli χ‖) *
        (∏ χ ∈ evenChars, ‖primitiveLog χ‖) := by
  let f (χ : Character) := Real.sqrt χ.conductor * ‖primitiveL χ 1‖
  have odds : ∏ χ ∈ oddChars, f χ = Real.pi^36 * ∏ χ ∈ oddChars, ‖primitiveBernoulli χ‖ := by
    rw [←odd_count, ←prod_const, ←prod_mul_distrib]
    exact prod_congr rfl (fun χ h => odd_value χ (mem_filter.mp h).2)
  have evens : ∏ χ ∈ evenChars, f χ = ∏ χ ∈ evenChars, ‖primitiveLog χ‖ :=
    prod_congr rfl (fun χ h => even_value χ (mem_filter.mp h).2.1 (mem_filter.mp h).2.2)
  calc
    _ = ∏ χ ∈ univ.erase (1:Character), f χ := by rw [←roots_product, ←prod_mul_distrib]
    _ = _ := by rw [←partition.2, prod_union partition.1, odds, evens]

#print axioms discrete_logs
#print axioms parameter
#print axioms conductor_eq
#print axioms unit_value
#print axioms primitive_value
#print axioms sign_value
#print axioms conductor_product
#print axioms odd_count
#print axioms even_count
#print axioms parity_product

end
end Proofs.Beal.Variable91Parity
