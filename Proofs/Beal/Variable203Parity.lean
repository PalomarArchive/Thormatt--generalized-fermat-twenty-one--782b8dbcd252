module

public import Proofs.Beal.Variable203Field
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Proofs.Beal.SeventeenLogDistribution
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

/-! # Primitive character values at conductor 203

The two coordinates record the images of 3 modulo 7 and 2 modulo 29.
They determine the true conductor, including for imprimitive characters.
-/

@[expose] public section
namespace Proofs.Beal.Variable203Parity

open Finset DirichletCharacter ZMod NumberField
open Variable203Field
open SeventeenLogDistribution (logSum)
open SeventeenParityValues (firstBernoulli even_norm odd_norm)
open scoped Classical ComplexConjugate
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 1024

abbrev Parameter := Fin 6 × Fin 4

def characterRoot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 12)

theorem root_order : IsPrimitiveRoot characterRoot 12 :=
  Complex.isPrimitiveRoot_exp 12 (by decide)

theorem half_power : characterRoot ^ 6 = -1 := by
  rw [characterRoot, ← Complex.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show (6:ℂ)*(2 * (Real.pi:ℂ) * Complex.I / 12) = (Real.pi:ℂ)*Complex.I by ring]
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

private theorem raw_values (χ : DirichletCharacter ℂ 203) {a : ZMod 203} (ha : IsUnit a) :
    χ a = (χ 59)^(log7 a.val) * (χ 176)^(log29 a.val) := by
  calc
    _ = χ (59^(log7 a.val) * 176^(log29 a.val)) := congrArg _ (gen_decompose _ ha)
    _ = _ := by rw [map_mul,map_pow,map_pow]

theorem exists_coordinates (χ : Character) : ∃ p : Parameter,
    (characterRoot^2)^p.1.val = χ.1 59 ∧ (characterRoot^3)^p.2.val = χ.1 176 := by
  let seven := (root_order.pow_of_dvd (p:=2) (by decide) (by decide)).eq_pow_of_pow_eq_one
    (show (χ.1 59)^6=1 by rw [←map_pow,show (59:ZMod 203)^6 = 1 by decide,map_one])
  let twentyNine := (root_order.pow_of_dvd (p:=3) (by decide) (by decide)).eq_pow_of_pow_eq_one
    (show (χ.1 176)^4=1 by rw [←map_pow,show (176:ZMod 203)^4 = 190 by decide, χ.property])
  exact ⟨(⟨seven.choose,seven.choose_spec.1⟩,⟨twentyNine.choose,twentyNine.choose_spec.1⟩),
    seven.choose_spec.2,twentyNine.choose_spec.2⟩

def coordinates (χ : Character) : Parameter := (exists_coordinates χ).choose

private theorem coordinates_spec (χ : Character) :
    (characterRoot^2)^(coordinates χ).1.val = χ.1 59 ∧
    (characterRoot^3)^(coordinates χ).2.val = χ.1 176 :=
  (exists_coordinates χ).choose_spec

theorem coordinates_injective : Function.Injective coordinates := by
  intro χ ψ h
  have a := (coordinates_spec χ).1
  have b := (coordinates_spec χ).2
  rw [h,(coordinates_spec ψ).1] at a
  rw [h,(coordinates_spec ψ).2] at b
  apply Subtype.ext
  exact MulChar.ext (fun u => by rw [raw_values χ.1 u.isUnit,
    raw_values ψ.1 u.isUnit,a,b])

private def remember (χ : DirichletCharacter ℂ 203) : Character × rootsOfUnity 7 ℂ :=
  (⟨χ^7, by
    rw [MulChar.pow_apply' χ (by decide : 7 ≠ 0),←map_pow,
      show (190:ZMod 203)^7=1 by decide,map_one]⟩,
    ⟨MulChar.equivToUnitHom χ step, by
      change (MulChar.equivToUnitHom χ step)^7=1
      rw [←map_pow,show step^7=1 by decide +kernel,map_one]⟩)

private theorem remember_inj : Function.Injective remember := by
  intro χ ψ h
  have pow7 : χ^7 = ψ^7 := congrArg (fun pair => pair.1.val) h
  have val190 : χ 190 = ψ 190 := by
    have eq : MulChar.equivToUnitHom χ step = MulChar.equivToUnitHom ψ step :=
      congrArg (fun pair => pair.2.val) h
    exact congrArg Units.val eq
  have powers (a : ZMod 203) : χ (a^7) = ψ (a^7) := by
    rw [map_pow,map_pow,← MulChar.pow_apply' χ (by decide : 7 ≠ 0),
      ← MulChar.pow_apply' ψ (by decide : 7 ≠ 0),pow7]
  have a : χ 59 = ψ 59 := by
    simpa only [show (59:ZMod 203)^7=59 by decide] using powers 59
  have b : χ 176 = ψ 176 := by
    have hn : χ (176^7) ≠ 0 := MulChar.apply_ne_zero_iff.mpr
      ((ZMod.isUnit_iff_coprime (n:=203) 176).mpr (by decide) |>.pow 7)
    apply mul_left_cancel₀ hn
    conv_rhs => rw [powers]
    rw [←map_mul,←map_mul,show (176:ZMod 203)^7*176=190^2 by decide,map_pow,map_pow,val190]
  exact MulChar.ext (fun u => by rw [raw_values χ u.isUnit,raw_values ψ u.isUnit,a,b])

private theorem card_lower : 24 ≤ Fintype.card Character := by
  have h := Nat.card_le_card_of_injective remember remember_inj
  rw [Nat.card_prod,Complex.card_rootsOfUnity,card_eq_totient_of_hasEnoughRootsOfUnity,
    show Nat.totient 203 = 168 by decide, Nat.card_eq_fintype_card] at h
  omega

def parameter : Character ≃ Parameter := Equiv.ofBijective coordinates
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨coordinates_injective,by
    apply le_antisymm (Fintype.card_le_of_injective _ coordinates_injective)
    exact (show Fintype.card Parameter = 24 by decide).le.trans card_lower⟩)

theorem card : Fintype.card Character = 24 :=
  (Fintype.card_congr parameter).trans (by decide)

theorem generator_values (χ : Character) :
    (characterRoot^2)^(parameter χ).1.val = χ.1 59 ∧ (characterRoot^3)^(parameter χ).2.val = χ.1 176 :=
  coordinates_spec χ

def exponent (p : Parameter) (a : ℕ) :=
  (2*p.1.val*log7 a + 3*p.2.val*log29 a)%12

theorem unit_value (χ : Character) {a : ZMod 203} (ha : IsUnit a) :
    χ.1 a = characterRoot^(exponent (parameter χ) a.val) := by
  rw [raw_values χ.1 ha, ←(generator_values χ).1, ←(generator_values χ).2,
    ←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_add]
  have periodic (n : ℕ) : characterRoot^(n%12) = characterRoot^n := by
    rw [root_order.eq_orderOf,pow_mod_orderOf]
  exact (show characterRoot^(exponent (parameter χ) a.val) = _ by
    unfold exponent
    rw [periodic,Nat.mul_assoc,Nat.mul_assoc]).symm

private theorem prime_conductor {d : ℕ} (hd : d ∣ 203) (g : ℕ) (hg : g.Coprime 203)
    (hg1 : (g : ZMod d) = 1) (χ : DirichletCharacter ℂ 203)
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

theorem small_conductors (χ : Character) :
    (χ.1.conductor ∣ 7 ↔ χ.1 176 = 1) ∧ (χ.1.conductor ∣ 29 ↔ χ.1 59 = 1) := by
  constructor
  · apply prime_conductor (d:=7) (by decide) 176 (by decide) (by decide)
    intro h u hu
    have zero : log7 (u:ZMod 203).val = 0 := by
      unfold log7
      rw [show (u:ZMod 203).val % 7 = 1 from hu]
      rfl
    change χ.1 176 = 1 at h
    rw [raw_values χ.1 u.isUnit,zero,h,pow_zero,one_pow,one_mul]
  · apply prime_conductor (d:=29) (by decide) 59 (by decide) (by decide)
    intro h u hu
    have zero : log29 (u:ZMod 203).val = 0 := by
      unfold log29
      rw [show (u:ZMod 203).val % 29 = 1 from hu]
      rfl
    change χ.1 59 = 1 at h
    rw [raw_values χ.1 u.isUnit,zero,h,pow_zero,one_pow,one_mul]

def level (p : Parameter) : ℕ :=
  (if p.1.val = 0 then 1 else 7) * (if p.2.val = 0 then 1 else 29)

/-- The true least conductor is the product of the primes with nontrivial coordinate. -/
theorem conductor_eq (χ : Character) : χ.1.conductor = level (parameter χ) := by
  have root6 : IsPrimitiveRoot (characterRoot^2) 6 :=
    root_order.pow_of_dvd (by decide : 2 ≠ 0) (by decide)
  have first : χ.1 59 = 1 ↔ (parameter χ).1.val = 0 := by
    rw [←(generator_values χ).1,←pow_zero (characterRoot^2)]
    exact ⟨root6.pow_inj (parameter χ).1.isLt (by decide),fun eq => congrArg _ eq⟩
  have root4 : IsPrimitiveRoot (characterRoot^3) 4 :=
    root_order.pow_of_dvd (by decide : 3 ≠ 0) (by decide)
  have second : χ.1 176 = 1 ↔ (parameter χ).2.val = 0 := by
    rw [←(generator_values χ).2,←pow_zero (characterRoot^3)]
    exact ⟨root4.pow_inj (parameter χ).2.isLt (by decide),fun eq => congrArg _ eq⟩
  have a := (small_conductors χ).1.trans second
  have b := (small_conductors χ).2.trans first
  have bound := Nat.le_of_dvd (by decide : 0<203) χ.1.conductor_dvd_level
  have divisors : ∀ k : Fin 204, k.val ∣ 203 →
      k.val = 1 ∨ k.val = 7 ∨ k.val = 29 ∨ k.val = 203 := by decide
  obtain h|h|h|h := divisors ⟨χ.1.conductor,by omega⟩ χ.1.conductor_dvd_level <;>
    change χ.1.conductor = _ at h <;>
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
  revert a b c
  decide +kernel

/-- Evaluation at the actual conductor, including a residue which fails
to be a unit at the larger level 203. -/
theorem primitive_value (χ : Character) {a : ℕ} (ha : a < 203) (hc : a.Coprime χ.1.conductor) :
    χ.1.primitiveCharacter (a : ZMod χ.1.conductor) = characterRoot ^ exponent (parameter χ) a := by
  let p := parameter χ
  let b := decide (p.1.val ≠ 0)
  let c := decide (p.2.val ≠ 0)
  let l := liftArg b c a
  have lev : χ.1.conductor = (if b then 7 else 1) * (if c then 29 else 1) := by
    simp [conductor_eq, level, b, c, p, ite_not]
  obtain ⟨cop, cong, seven, prime⟩ := lift_table b c ⟨a,ha⟩ (lev ▸ hc)
  have lt : l < 203 := Nat.mod_lt _ (by decide)
  have cast : (a : ZMod χ.1.conductor) = l :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (lev ▸ cong)
  rw [cast]
  have induced := χ.1.primitiveCharacter_apply_of_isCoprime cop.isCoprime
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
  have h₂₉ : 3*p.2.val*log29 l = 3*p.2.val*log29 a := by
    by_cases h : p.2.val = 0
    · simp [h]
    · rw [show log29 l = _ from prime (by simp [c,h])]
  rw [h₇,h₂₉]

theorem sign_value (χ : Character) :
    χ.1 (-1) = (-1:ℂ)^((parameter χ).1.val+(parameter χ).2.val) := by
  have eq := raw_values χ.1 (a:=(-1)) (by simp)
  rw [show log7 (-1:ZMod 203).val = 3 by decide,
      show log29 (-1:ZMod 203).val = 14 by decide,
      pow_eq_pow_of_modEq (by decide : 14 ≡ 2 [MOD 4])
        (show (χ.1 176)^4=1 by rw [← map_pow, show (176:ZMod 203)^4=190 by decide,χ.property]),
      ←(generator_values χ).1,←(generator_values χ).2] at eq
  rw [eq,pow_add,←half_power]
  congr 1 <;> simp only [←pow_mul] <;> congr 1 <;> omega

theorem odd_iff (χ : Character) : χ.1.Odd ↔ ((parameter χ).1.val+(parameter χ).2.val)%2 = 1 := by
  rw [DirichletCharacter.Odd,sign_value,neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1:ℂ) ≠ 1),
    Nat.odd_iff]

theorem even_iff (χ : Character) : χ.1.Even ↔ ((parameter χ).1.val+(parameter χ).2.val)%2 = 0 := by
  rw [DirichletCharacter.Even,sign_value,neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℂ) ≠ 1),
    Nat.even_iff]

/-- Product of the actual primitive conductors, including the conductor-one character. -/
theorem conductor_product : (∏ χ : Character, χ.1.conductor) = 7^20 * 29^18 := by
  calc
    _ = ∏ p : Parameter, level p := Fintype.prod_equiv parameter _ _ conductor_eq
    _ = _ := by decide +kernel

def oddChars := univ.filter (fun χ : Character => χ.1.Odd)
def primitiveL (χ : Character) (s : ℂ) : ℂ :=
  @DirichletCharacter.LFunction χ.1.conductor ⟨χ.1.conductor_ne_zero⟩ χ.1.primitiveCharacter s

def primitiveBernoulli (χ : Character) : ℂ :=
  @firstBernoulli χ.1.conductor ⟨χ.1.conductor_ne_zero⟩ χ.1.primitiveCharacter

def primitiveLog (χ : Character) : ℂ :=
  @logSum χ.1.conductor ⟨χ.1.conductor_ne_zero⟩ χ.1.primitiveCharacter

theorem odd_count : oddChars.card = 12 := by
  let I := {p : Parameter // (p.1.val + p.2.val) % 2 = 1}
  let equiv : {χ : Character // χ.1.Odd} ≃ I :=
    parameter.subtypeEquiv (fun χ => odd_iff χ)
  simpa only [oddChars, Fintype.card_subtype] using
    (Fintype.card_congr equiv).trans (show Fintype.card I = 12 by decide +kernel)

theorem partition : Disjoint oddChars evenChars ∧ oddChars ∪ evenChars = univ.filter (fun χ : Character => χ.1 ≠ 1) := by
  constructor
  · apply disjoint_left.mpr
    intro χ ho he
    exact χ.1.not_even_and_odd ⟨(mem_filter.mp he).2.2,(mem_filter.mp ho).2⟩
  · ext χ
    simp only [oddChars,evenChars,mem_union,mem_filter,mem_univ,true_and]
    exact ⟨fun h => h.elim (fun o eq => χ.1.not_even_and_odd ⟨eq ▸ even_one,o⟩) And.left,
      fun hn => χ.1.even_or_odd.elim (fun e => Or.inr ⟨hn,e⟩) Or.inl⟩

theorem even_count : evenChars.card = 11 := by
  let I := {p : Parameter // (p.1.val+p.2.val)%2=0 ∧ level p ≠ 1}
  have equiv (χ : Character) : (χ.1 ≠ 1 ∧ χ.1.Even) ↔
      (parameter χ).1.val+(parameter χ).2.val ≡ 0 [MOD 2] ∧ level (parameter χ) ≠ 1 := by
    rw [← conductor_eq,even_iff,ne_eq,ne_eq,eq_one_iff_conductor_eq_one]
    exact and_comm
  let e : {χ : Character // χ.1 ≠ 1 ∧ χ.1.Even} ≃ I := parameter.subtypeEquiv equiv
  simpa only [evenChars,Fintype.card_subtype] using
    (Fintype.card_congr e).trans (show Fintype.card I = 11 by decide +kernel)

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
    χ.1.primitiveCharacter (-1) = χ.1 (-1) := by
  simpa only [Int.cast_neg,Int.cast_one] using
    χ.1.primitiveCharacter_apply_of_isCoprime (a:=(-1:ℤ)) ⟨-1,0,by norm_num⟩

private theorem even_value (χ : Character) (hn : χ.1 ≠ 1) (he : χ.1.Even) :
    Real.sqrt χ.1.conductor * ‖primitiveL χ 1‖ = ‖primitiveLog χ‖ := by
  let : NeZero χ.1.conductor := ⟨χ.1.conductor_ne_zero⟩
  have parity : χ.1.primitiveCharacter⁻¹.Even := by
    change χ.1.primitiveCharacter⁻¹ (-1) = 1
    rw [MulChar.inv_apply_eq_inv',primitive_sign,show χ.1 (-1)=1 from he,inv_one]
  have eq := even_norm (fun eq => hn (eq_one_iff_conductor_eq_one.mpr eq))
    χ.1.primitiveCharacter_isPrimitive.inv parity
  rw [inv_inv] at eq
  change _ = ‖logSum χ.1.primitiveCharacter⁻¹‖ at eq
  rw [log_inverse,RCLike.norm_conj] at eq
  exact eq

private theorem odd_value (χ : Character) (ho : χ.1.Odd) :
    Real.sqrt χ.1.conductor * ‖primitiveL χ 1‖ = Real.pi * ‖primitiveBernoulli χ‖ := by
  let : NeZero χ.1.conductor := ⟨χ.1.conductor_ne_zero⟩
  have hn : χ.1 ≠ 1 := fun eq => χ.1.not_even_and_odd ⟨eq ▸ even_one,ho⟩
  have parity : χ.1.primitiveCharacter⁻¹.Odd := by
    change χ.1.primitiveCharacter⁻¹ (-1) = -1
    rw [MulChar.inv_apply_eq_inv',primitive_sign,show χ.1 (-1)= -1 from ho,inv_neg,inv_one]
  have eq := odd_norm (fun eq => hn (eq_one_iff_conductor_eq_one.mpr eq))
    χ.1.primitiveCharacter_isPrimitive.inv parity
  rw [inv_inv,bernoulli_inverse,RCLike.norm_conj] at eq
  exact eq

private theorem roots_product :
    (∏ χ ∈ univ.filter (fun χ : Character => χ.1 ≠ 1), Real.sqrt χ.1.conductor) = Real.sqrt (7^20 * 29^18) := by
  have all : (∏ χ : Character, (χ.1.conductor:ℝ)) = 7^20 * 29^18 := by exact_mod_cast conductor_product
  have remove : (∏ χ ∈ univ.filter (fun χ : Character => χ.1 ≠ 1), (χ.1.conductor:ℝ)) =
      ∏ χ : Character, (χ.1.conductor:ℝ) := by
    rw [prod_filter]
    apply prod_congr rfl
    intro χ _
    by_cases h : χ.1 = 1
    · simp [h,conductor_one]
    · simp [h]
  rw [←Real.sqrt_prod _ (fun _ _ => by positivity),remove,all]

/-- Factor the residue into the odd primitive Bernoulli product and the even
primitive logarithm product. All quantities refer to the actual characters. -/
theorem parity_product :
    Real.sqrt ((7:ℝ)^20 * 29^18) *
        (∏ χ ∈ univ.filter (fun χ : Character => χ.1 ≠ 1), ‖primitiveL χ 1‖) =
      Real.pi^12 * (∏ χ ∈ oddChars, ‖primitiveBernoulli χ‖) *
        (∏ χ ∈ evenChars, ‖primitiveLog χ‖) := by
  let f (χ : Character) := Real.sqrt χ.1.conductor * ‖primitiveL χ 1‖
  have odds : ∏ χ ∈ oddChars, f χ = Real.pi^12 * ∏ χ ∈ oddChars, ‖primitiveBernoulli χ‖ := by
    rw [←odd_count, ←prod_const, ←prod_mul_distrib]
    exact prod_congr rfl (fun χ h => odd_value χ (mem_filter.mp h).2)
  have evens : ∏ χ ∈ evenChars, f χ = ∏ χ ∈ evenChars, ‖primitiveLog χ‖ :=
    prod_congr rfl (fun χ h => even_value χ (mem_filter.mp h).2.1 (mem_filter.mp h).2.2)
  calc
    _ = ∏ χ ∈ univ.filter (fun χ : Character => χ.1 ≠ 1), f χ := by rw [←roots_product, ←prod_mul_distrib]
    _ = _ := by rw [←partition.2, prod_union partition.1, odds, evens]

#print axioms discrete_logs
#print axioms parameter
#print axioms small_conductors
#print axioms conductor_eq
#print axioms unit_value
#print axioms primitive_value
#print axioms sign_value
#print axioms conductor_product
#print axioms odd_count
#print axioms even_count
#print axioms parity_product

end
end Proofs.Beal.Variable203Parity
