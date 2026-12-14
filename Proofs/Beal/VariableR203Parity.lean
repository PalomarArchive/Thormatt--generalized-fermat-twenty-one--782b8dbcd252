module

public import Proofs.Beal.VariableR203Zeta
public import Proofs.Beal.SeventeenLogDistribution
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

/-! # Primitive character values at conductor 203

The two coordinates record the images of 3 modulo 7 and 2 modulo 29.
They determine the true conductor, including for imprimitive characters.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203Parity

open Finset DirichletCharacter ZMod NumberField
open VariableR203Zeta (Character primitiveL)
open SeventeenLogDistribution (logSum)
open SeventeenParityValues (firstBernoulli even_norm odd_norm)
open scoped Classical ComplexConjugate
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 5700000
set_option exponentiation.threshold 2048

abbrev Parameter := Fin 6 × Fin 28

def characterRoot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 84)

theorem root_order : IsPrimitiveRoot characterRoot 84 :=
  Complex.isPrimitiveRoot_exp 84 (by decide)

theorem half_power : characterRoot ^ 42 = -1 := by
  rw [characterRoot, ← Complex.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show (42:ℂ)*(2 * (Real.pi:ℂ) * Complex.I / 84) = (Real.pi:ℂ)*Complex.I by ring]
  exact Complex.exp_pi_mul_I

def log7 (a : ℕ) : ℕ := #[0, 0, 2, 1, 4, 5, 3][a % 7]!

def log29 (a : ℕ) : ℕ :=
  #[0, 0, 1, 5, 2, 22, 6, 12, 3, 10, 23, 25, 7, 18, 13, 27, 4, 21, 11, 9, 24, 17, 26, 20, 8, 16, 19, 15, 14][a % 29]!

theorem discrete_logs :
    (∀ a : Fin 7, a ≠ 0 → 3^(log7 a.val) % 7 = a.val) ∧
    (∀ a : Fin 29, a ≠ 0 → 2^(log29 a.val) % 29 = a.val) := by decide

private theorem gen_decompose (a : ZMod 203) (ha : IsUnit a) :
    a = 59^(log7 a.val) * 176^(log29 a.val) := by
  have tab : ∀ j : Fin 203, j.val.Coprime 203 →
      (j.val : ZMod 203) = 59^(log7 j.val) * 176^(log29 j.val) := by decide +kernel
  simpa using tab ⟨a.val,a.val_lt⟩ ((ZMod.isUnit_iff_coprime ..).mp
    (show IsUnit ((a.val : ℕ) : ZMod 203) by rwa [natCast_zmod_val]))

private theorem value_by_generators (χ : Character) {a : ZMod 203} (ha : IsUnit a) :
    χ a = (χ 59)^(log7 a.val) * (χ 176)^(log29 a.val) := by
  calc
    _ = χ (59^(log7 a.val) * 176^(log29 a.val)) := congrArg _ (gen_decompose _ ha)
    _ = _ := by rw [map_mul,map_pow,map_pow]

theorem exists_coordinates (χ : Character) : ∃ p : Parameter,
    (characterRoot^14)^p.1.val = χ 59 ∧ (characterRoot^3)^p.2.val = χ 176 := by
  let seven := (root_order.pow_of_dvd (p:=14) (by decide) (by decide)).eq_pow_of_pow_eq_one
    (show (χ 59)^6=1 by rw [←map_pow,show (59:ZMod 203)^6 = 1 by decide,map_one])
  let large := (root_order.pow_of_dvd (p:=3) (by decide) (by decide)).eq_pow_of_pow_eq_one
    (show (χ 176)^28=1 by rw [←map_pow,show (176:ZMod 203)^28 = 1 by decide,map_one])
  exact ⟨(⟨seven.choose,seven.choose_spec.1⟩,⟨large.choose,large.choose_spec.1⟩),
    seven.choose_spec.2,large.choose_spec.2⟩

def coordinates (χ : Character) : Parameter := (exists_coordinates χ).choose

private theorem coordinates_spec (χ : Character) :
    (characterRoot^14)^(coordinates χ).1.val = χ 59 ∧
    (characterRoot^3)^(coordinates χ).2.val = χ 176 :=
  (exists_coordinates χ).choose_spec

theorem coordinates_injective : Function.Injective coordinates := by
  intro χ ψ h
  have a := (coordinates_spec χ).1
  have b := (coordinates_spec χ).2
  rw [h,(coordinates_spec ψ).1] at a
  rw [h,(coordinates_spec ψ).2] at b
  exact MulChar.ext (fun u => by rw [value_by_generators χ u.isUnit,
    value_by_generators ψ u.isUnit,a,b])

/-- Coordinates relative to 3 mod 7 and 2 mod 29, using the same root as the exact finite sums. -/
def parameter : Character ≃ Parameter := Equiv.ofBijective coordinates
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨coordinates_injective,by
    rw [←Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
    decide⟩)

theorem generator_values (χ : Character) :
    (characterRoot^14)^(parameter χ).1.val = χ 59 ∧ (characterRoot^3)^(parameter χ).2.val = χ 176 :=
  coordinates_spec χ

def exponent (p : Parameter) (a : ℕ) :=
  (14*p.1.val*log7 a + 3*p.2.val*log29 a)%84

theorem unit_value (χ : Character) {a : ZMod 203} (ha : IsUnit a) :
    χ a = characterRoot^(exponent (parameter χ) a.val) := by
  rw [value_by_generators χ ha, ←(generator_values χ).1, ←(generator_values χ).2,
    ←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_add]
  have periodic (n : ℕ) : characterRoot^(n%84) = characterRoot^n := by
    rw [root_order.eq_orderOf,pow_mod_orderOf]
  exact (show characterRoot^(exponent (parameter χ) a.val) = _ by
    unfold exponent
    rw [periodic,Nat.mul_assoc,Nat.mul_assoc]).symm

private theorem prime_conductor {d : ℕ} (hd : d ∣ 203) (g : ℕ) (hg : g.Coprime 203)
    (hg1 : (g : ZMod d) = 1) (χ : Character)
    (kernel : χ (g : ZMod 203) = 1 → ∀ u : (ZMod 203)ˣ,
      (u:ZMod 203).val ≡ 1 [MOD d] → χ u = 1) :
    χ.conductor ∣ d ↔ χ (g : ZMod 203) = 1 := by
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
    (χ.conductor ∣ 7 ↔ χ 176 = 1) ∧ (χ.conductor ∣ 29 ↔ χ 59 = 1) := by
  constructor
  · apply prime_conductor (d:=7) (by decide) 176 (by decide) (by decide)
    intro h u hu
    have zero : log7 (u:ZMod 203).val = 0 := by
      unfold log7
      rw [show (u:ZMod 203).val % 7 = 1 from hu]
      rfl
    change χ 176 = 1 at h
    rw [value_by_generators χ u.isUnit,zero,h,pow_zero,one_pow,one_mul]
  · apply prime_conductor (d:=29) (by decide) 59 (by decide) (by decide)
    intro h u hu
    have zero : log29 (u:ZMod 203).val = 0 := by
      unfold log29
      rw [show (u:ZMod 203).val % 29 = 1 from hu]
      rfl
    change χ 59 = 1 at h
    rw [value_by_generators χ u.isUnit,zero,h,pow_zero,one_pow,one_mul]

def level (p : Parameter) : ℕ :=
  (if p.1.val = 0 then 1 else 7) * (if p.2.val = 0 then 1 else 29)

/-- The true least conductor is the product of the primes with nontrivial coordinate. -/
theorem conductor_eq (χ : Character) : χ.conductor = level (parameter χ) := by
  have root6 : IsPrimitiveRoot (characterRoot^14) 6 :=
    root_order.pow_of_dvd (by decide : 14 ≠ 0) (by decide)
  have first : χ 59 = 1 ↔ (parameter χ).1.val = 0 := by
    rw [←(generator_values χ).1,←pow_zero (characterRoot^14)]
    exact ⟨root6.pow_inj (parameter χ).1.isLt (by decide),fun eq => congrArg _ eq⟩
  have root28 : IsPrimitiveRoot (characterRoot^3) 28 :=
    root_order.pow_of_dvd (by decide : 3 ≠ 0) (by decide)
  have second : χ 176 = 1 ↔ (parameter χ).2.val = 0 := by
    rw [←(generator_values χ).2,←pow_zero (characterRoot^3)]
    exact ⟨root28.pow_inj (parameter χ).2.isLt (by decide),fun eq => congrArg _ eq⟩
  have a := (small_conductors χ).1.trans second
  have b := (small_conductors χ).2.trans first
  have bound := Nat.le_of_dvd (by decide : 0<203) χ.conductor_dvd_level
  have divisors : ∀ k : Fin 204, k.val ∣ 203 →
      k.val = 1 ∨ k.val = 7 ∨ k.val = 29 ∨ k.val = 203 := by decide
  obtain h|h|h|h := divisors ⟨χ.conductor,by omega⟩ χ.conductor_dvd_level <;>
    change χ.conductor = _ at h <;>
    simp only [level,←a,←b,h] <;> decide

/-- Lift a residue at a primitive conductor to a unit modulo 203,
filling the unused prime components with one. -/
private def liftArg (useSeven usePrime : Bool) (a : ℕ) : ℕ :=
  (29 * (if useSeven then a else 1) + 175 * (if usePrime then a else 1)) % 203

private theorem lift_table (b c : Bool) (a : Fin 203)
    (cop : a.val.Coprime ((if b then 7 else 1) * (if c then 29 else 1))) :
    (liftArg b c a.val).Coprime 203 ∧
    a.val ≡ liftArg b c a.val [MOD (if b then 7 else 1) * (if c then 29 else 1)] ∧
    (b = true → log7 (liftArg b c a.val) = log7 a.val) ∧
    (c = true → log29 (liftArg b c a.val) = log29 a.val) := by
  let A := if b then a.val else 1
  let C := if c then a.val else 1
  have eq7 : liftArg b c a.val ≡ A [MOD 7] := by
    change (29*A+175*C)%203%7=A%7
    rw [Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 203)]
    simpa only [Nat.ModEq,one_mul,zero_mul,add_zero] using
      (((by decide : 29 ≡ 1 [MOD 7]).mul_right A).add
        ((by decide : 175 ≡ 0 [MOD 7]).mul_right C))
  have eq29 : liftArg b c a.val ≡ C [MOD 29] := by
    change (29*A+175*C)%203%29=C%29
    rw [Nat.mod_mod_of_dvd _ (by decide : 29 ∣ 203)]
    simpa only [Nat.ModEq,one_mul,zero_mul,zero_add] using
      (((by decide : 29 ≡ 0 [MOD 29]).mul_right A).add
        ((by decide : 175 ≡ 1 [MOD 29]).mul_right C))
  have first : A.Coprime 7 := by
    by_cases hb : b = true
    · have e := Nat.Coprime.of_dvd_right (dvd_mul_right (if b then 7 else 1) _) cop
      simpa only [A,hb,ite_true] using e
    · simp [A,hb]
  have second : C.Coprime 29 := by
    by_cases hc : c = true
    · have e := Nat.Coprime.of_dvd_right (dvd_mul_left (if c then 29 else 1) _) cop
      simpa only [C,hc,ite_true] using e
    · simp [C,hc]
  refine ⟨?_,?_,?_,?_⟩
  · change (liftArg b c a.val).Coprime (7*29)
    apply Nat.Coprime.mul_right
    · exact eq7.gcd_eq.trans first
    · exact eq29.gcd_eq.trans second
  · cases b <;> cases c
    · simp [Nat.ModEq,Nat.mod_one]
    · simpa [C] using eq29.symm
    · simpa [A] using eq7.symm
    · exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 7 29)).mp
        ⟨eq7.symm,eq29.symm⟩
  · intro hb
    have e : liftArg b c a.val % 7 = a.val % 7 := by simpa [Nat.ModEq,A,hb] using eq7
    simp only [log7,e]
  · intro hc
    have e : liftArg b c a.val % 29 = a.val % 29 := by simpa [Nat.ModEq,C,hc] using eq29
    simp only [log29,e]

/-- Evaluation at the actual conductor, including a residue which fails
to be a unit at the larger level 203. -/
theorem primitive_value (χ : Character) {a : ℕ} (ha : a < 203) (hc : a.Coprime χ.conductor) :
    χ.primitiveCharacter (a : ZMod χ.conductor) = characterRoot ^ exponent (parameter χ) a := by
  let p := parameter χ
  let b := decide (p.1.val ≠ 0)
  let c := decide (p.2.val ≠ 0)
  let l := liftArg b c a
  have lev : χ.conductor = (if b then 7 else 1) * (if c then 29 else 1) := by
    simp [conductor_eq, level, b, c, p, ite_not]
  obtain ⟨cop, cong, seven, prime⟩ := lift_table b c ⟨a,ha⟩ (lev ▸ hc)
  have lt : l < 203 := Nat.mod_lt _ (by decide)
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
  have h₇ : 14*p.1.val*log7 l = 14*p.1.val*log7 a := by
    by_cases h : p.1.val = 0
    · simp [h]
    · rw [show log7 l = _ from seven (by simp [b,h])]
  have h₂₉ : 3*p.2.val*log29 l = 3*p.2.val*log29 a := by
    by_cases h : p.2.val = 0
    · simp [h]
    · rw [show log29 l = _ from prime (by simp [c,h])]
  rw [h₇,h₂₉]

theorem sign_value (χ : Character) :
    χ (-1) = (-1:ℂ)^((parameter χ).1.val+(parameter χ).2.val) := by
  have eq := value_by_generators χ (a:=(-1)) (by simp)
  rw [show log7 (-1:ZMod 203).val = 3 by decide,
      show log29 (-1:ZMod 203).val = 14 by decide,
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
theorem conductor_product : (∏ χ : Character, χ.conductor) = 7^140 * 29^162 := by
  calc
    _ = ∏ p : Parameter, level p := Fintype.prod_equiv parameter _ _ conductor_eq
    _ = _ := by decide +kernel

def oddChars := univ.filter (fun χ : Character => χ.Odd)
def evenChars := univ.filter (fun χ : Character => χ ≠ 1 ∧ χ.Even)

def primitiveBernoulli (χ : Character) : ℂ :=
  @firstBernoulli χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter

def primitiveLog (χ : Character) : ℂ :=
  @logSum χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter

theorem odd_count : oddChars.card = 84 := by
  let I := {p : Parameter // (p.1.val + p.2.val) % 2 = 1}
  let equiv : {χ : Character // χ.Odd} ≃ I :=
    parameter.subtypeEquiv (fun χ => odd_iff χ)
  simpa only [oddChars, Fintype.card_subtype] using
    (Fintype.card_congr equiv).trans (show Fintype.card I = 84 by decide +kernel)

theorem partition : Disjoint oddChars evenChars ∧ oddChars ∪ evenChars = univ.erase (1 : Character) := by
  constructor
  · apply disjoint_left.mpr
    intro χ ho he
    exact χ.not_even_and_odd ⟨(mem_filter.mp he).2.2,(mem_filter.mp ho).2⟩
  · ext χ
    simp only [oddChars,evenChars,mem_union,mem_filter,mem_univ,true_and,mem_erase,and_true]
    exact ⟨fun h => h.elim (fun o eq => χ.not_even_and_odd ⟨eq ▸ even_one,o⟩) And.left,
      fun hn => χ.even_or_odd.elim (fun e => Or.inr ⟨hn,e⟩) Or.inl⟩

theorem even_count : evenChars.card = 83 := by
  have sizes := congrArg Finset.card partition.2
  rw [card_union_of_disjoint partition.1, odd_count, card_erase_of_mem (mem_univ _), card_univ,
    ← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity] at sizes
  rw [show Nat.totient 203 = 168 by decide] at sizes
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
    (∏ χ ∈ univ.erase (1 : Character), Real.sqrt χ.conductor) = Real.sqrt (7^140 * 29^162) := by
  have all : (∏ χ : Character, (χ.conductor:ℝ)) = 7^140 * 29^162 := by exact_mod_cast conductor_product
  have remove := mul_prod_erase univ (fun χ : Character => (χ.conductor:ℝ)) (mem_univ 1)
  simp only [conductor_one,Nat.cast_one,one_mul] at remove
  rw [←Real.sqrt_prod _ (fun _ _ => by positivity),remove,all]

/-- Factor the residue into the odd primitive Bernoulli product and the even
primitive logarithm product. All quantities refer to the actual characters. -/
theorem parity_product :
    Real.sqrt ((7:ℝ)^140 * 29^162) *
        (∏ χ ∈ univ.erase (1:Character), ‖primitiveL χ 1‖) =
      Real.pi^84 * (∏ χ ∈ oddChars, ‖primitiveBernoulli χ‖) *
        (∏ χ ∈ evenChars, ‖primitiveLog χ‖) := by
  let f (χ : Character) := Real.sqrt χ.conductor * ‖primitiveL χ 1‖
  have odds : ∏ χ ∈ oddChars, f χ = Real.pi^84 * ∏ χ ∈ oddChars, ‖primitiveBernoulli χ‖ := by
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
end Proofs.Beal.VariableR203Parity
