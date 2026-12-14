module

public import Proofs.Beal.Variable1379Field
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Proofs.Beal.SeventeenLogDistribution
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

/-! # Primitive character values at conductor 1379

The two coordinates record the images of 3 modulo 7 and 2 modulo 197.
They determine the true conductor, including for imprimitive characters.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Parity

open Finset DirichletCharacter ZMod NumberField
open Variable1379Field
open SeventeenLogDistribution (logSum)
open SeventeenParityValues (firstBernoulli even_norm odd_norm)
open scoped Classical ComplexConjugate
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 5600000
set_option exponentiation.threshold 2048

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

def log197 (a : ℕ) : ℕ :=
  #[0, 0, 1, 181, 2, 89, 182, 146, 3, 166, 90, 29, 183, 25, 147, 74, 4, 159, 167, 154,
    91, 131, 30, 120, 184, 178, 26, 151, 148, 36, 75, 141, 5, 14, 160, 39, 168, 192, 155, 10,
    92, 110, 132, 78, 31, 59, 121, 66, 185, 96, 179, 144, 27, 72, 152, 118, 149, 139, 37, 8,
    76, 64, 142, 116, 6, 114, 15, 17, 161, 105, 40, 19, 169, 45, 193, 163, 156, 175, 11, 107,
    93, 136, 111, 42, 133, 52, 79, 21, 32, 55, 60, 171, 122, 126, 67, 47, 186, 82, 97, 195,
    180, 88, 145, 165, 28, 24, 73, 158, 153, 130, 119, 177, 150, 35, 140, 13, 38, 191, 9, 109,
    77, 58, 65, 95, 143, 71, 117, 138, 7, 63, 115, 113, 16, 104, 18, 44, 162, 174, 106, 135,
    41, 51, 20, 54, 170, 125, 46, 81, 194, 87, 164, 23, 157, 129, 176, 34, 12, 190, 108, 57,
    94, 70, 137, 62, 112, 103, 43, 173, 134, 50, 53, 124, 80, 86, 22, 128, 33, 189, 56, 69,
    61, 102, 172, 49, 123, 85, 127, 188, 68, 101, 48, 84, 187, 100, 83, 99, 98][a % 197]!

theorem discrete_logs :
    (∀ a : Fin 7, a ≠ 0 → 3^(log7 a.val) % 7 = a.val) ∧
    (∀ a : Fin 197, a ≠ 0 → 2^(log197 a.val) % 197 = a.val) := by decide

private theorem gen_decompose (a : ZMod 1379) (ha : IsUnit a) :
    a = 395^(log7 a.val) * 1184^(log197 a.val) := by
  have tab : ∀ j : Fin 1379, j.val.Coprime 1379 →
      (j.val : ZMod 1379) = 395^(log7 j.val) * 1184^(log197 j.val) := by decide +kernel
  simpa using tab ⟨a.val,a.val_lt⟩ ((ZMod.isUnit_iff_coprime ..).mp
    (show IsUnit ((a.val : ℕ) : ZMod 1379) by rwa [natCast_zmod_val]))

private theorem raw_values (χ : DirichletCharacter ℂ 1379) {a : ZMod 1379} (ha : IsUnit a) :
    χ a = (χ 395)^(log7 a.val) * (χ 1184)^(log197 a.val) := by
  calc
    _ = χ (395^(log7 a.val) * 1184^(log197 a.val)) := congrArg _ (gen_decompose _ ha)
    _ = _ := by rw [map_mul,map_pow,map_pow]

theorem exists_coordinates (χ : Character) : ∃ p : Parameter,
    (characterRoot^2)^p.1.val = χ.1 395 ∧ (characterRoot^3)^p.2.val = χ.1 1184 := by
  let seven := (root_order.pow_of_dvd (p:=2) (by decide) (by decide)).eq_pow_of_pow_eq_one
    (show (χ.1 395)^6=1 by rw [←map_pow,show (395:ZMod 1379)^6 = 1 by decide,map_one])
  let large := (root_order.pow_of_dvd (p:=3) (by decide) (by decide)).eq_pow_of_pow_eq_one
    (show (χ.1 1184)^4=1 by rw [←map_pow,show (1184:ZMod 1379)^4 = 1198 by decide, χ.property])
  exact ⟨(⟨seven.choose,seven.choose_spec.1⟩,⟨large.choose,large.choose_spec.1⟩),
    seven.choose_spec.2,large.choose_spec.2⟩

def coordinates (χ : Character) : Parameter := (exists_coordinates χ).choose

private theorem coordinates_spec (χ : Character) :
    (characterRoot^2)^(coordinates χ).1.val = χ.1 395 ∧
    (characterRoot^3)^(coordinates χ).2.val = χ.1 1184 :=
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

private def remember (χ : DirichletCharacter ℂ 1379) : Character × rootsOfUnity 49 ℂ :=
  (⟨χ^49, by
    rw [MulChar.pow_apply' χ (by decide : 49 ≠ 0),←map_pow,
      show (1198:ZMod 1379)^49=1 by decide,map_one]⟩,
    ⟨MulChar.equivToUnitHom χ step, by
      change (MulChar.equivToUnitHom χ step)^49=1
      rw [←map_pow,show step^49=1 by decide +kernel,map_one]⟩)

private theorem remember_inj : Function.Injective remember := by
  intro χ ψ h
  have pow49 : χ^49 = ψ^49 := congrArg (fun pair => pair.1.val) h
  have val1198 : χ 1198 = ψ 1198 := by
    have eq : MulChar.equivToUnitHom χ step = MulChar.equivToUnitHom ψ step :=
      congrArg (fun pair => pair.2.val) h
    exact congrArg Units.val eq
  have powers (a : ZMod 1379) : χ (a^49) = ψ (a^49) := by
    rw [map_pow,map_pow,← MulChar.pow_apply' χ (by decide : 49 ≠ 0),
      ← MulChar.pow_apply' ψ (by decide : 49 ≠ 0),pow49]
  have a : χ 395 = ψ 395 := by
    simpa only [show (395:ZMod 1379)^49=395 by decide] using powers 395
  have b : χ 1184 = ψ 1184 := by
    have eq := powers 1184
    have reduce : (1184:ZMod 1379)^49 = 1198^12*1184 := by decide
    rw [reduce,map_mul,map_mul,map_pow,map_pow,val1198] at eq
    have hn : ψ 1198 ≠ 0 := MulChar.apply_ne_zero_iff.mpr
      ((ZMod.isUnit_iff_coprime (n:=1379) 1198).mpr (by decide))
    exact mul_left_cancel₀ (pow_ne_zero _ hn) eq
  exact MulChar.ext (fun u => by rw [raw_values χ u.isUnit,raw_values ψ u.isUnit,a,b])

private theorem card_lower : 24 ≤ Fintype.card Character := by
  have h := Nat.card_le_card_of_injective remember remember_inj
  rw [Nat.card_prod,Complex.card_rootsOfUnity,card_eq_totient_of_hasEnoughRootsOfUnity,
    show Nat.totient 1379 = 1176 by decide, Nat.card_eq_fintype_card] at h
  omega

def parameter : Character ≃ Parameter := Equiv.ofBijective coordinates
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨coordinates_injective,by
    apply le_antisymm (Fintype.card_le_of_injective _ coordinates_injective)
    exact (show Fintype.card Parameter = 24 by decide).le.trans card_lower⟩)

theorem card : Fintype.card Character = 24 :=
  (Fintype.card_congr parameter).trans (by decide)

theorem generator_values (χ : Character) :
    (characterRoot^2)^(parameter χ).1.val = χ.1 395 ∧ (characterRoot^3)^(parameter χ).2.val = χ.1 1184 :=
  coordinates_spec χ

def exponent (p : Parameter) (a : ℕ) :=
  (2*p.1.val*log7 a + 3*p.2.val*log197 a)%12

theorem unit_value (χ : Character) {a : ZMod 1379} (ha : IsUnit a) :
    χ.1 a = characterRoot^(exponent (parameter χ) a.val) := by
  rw [raw_values χ.1 ha, ←(generator_values χ).1, ←(generator_values χ).2,
    ←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_add]
  have periodic (n : ℕ) : characterRoot^(n%12) = characterRoot^n := by
    rw [root_order.eq_orderOf,pow_mod_orderOf]
  exact (show characterRoot^(exponent (parameter χ) a.val) = _ by
    unfold exponent
    rw [periodic,Nat.mul_assoc,Nat.mul_assoc]).symm

private theorem prime_conductor {d : ℕ} (hd : d ∣ 1379) (g : ℕ) (hg : g.Coprime 1379)
    (hg1 : (g : ZMod d) = 1) (χ : DirichletCharacter ℂ 1379)
    (kernel : χ (g : ZMod 1379) = 1 → ∀ u : (ZMod 1379)ˣ,
      (u:ZMod 1379).val ≡ 1 [MOD d] → χ u = 1) :
    χ.conductor ∣ d ↔ χ (g : ZMod 1379) = 1 := by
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
    (χ.1.conductor ∣ 7 ↔ χ.1 1184 = 1) ∧ (χ.1.conductor ∣ 197 ↔ χ.1 395 = 1) := by
  constructor
  · apply prime_conductor (d:=7) (by decide) 1184 (by decide) (by decide)
    intro h u hu
    have zero : log7 (u:ZMod 1379).val = 0 := by
      unfold log7
      rw [show (u:ZMod 1379).val % 7 = 1 from hu]
      rfl
    change χ.1 1184 = 1 at h
    rw [raw_values χ.1 u.isUnit,zero,h,pow_zero,one_pow,one_mul]
  · apply prime_conductor (d:=197) (by decide) 395 (by decide) (by decide)
    intro h u hu
    have zero : log197 (u:ZMod 1379).val = 0 := by
      unfold log197
      rw [show (u:ZMod 1379).val % 197 = 1 from hu]
      rfl
    change χ.1 395 = 1 at h
    rw [raw_values χ.1 u.isUnit,zero,h,pow_zero,one_pow,one_mul]

def level (p : Parameter) : ℕ :=
  (if p.1.val = 0 then 1 else 7) * (if p.2.val = 0 then 1 else 197)

/-- The true least conductor is the product of the primes with nontrivial coordinate. -/
theorem conductor_eq (χ : Character) : χ.1.conductor = level (parameter χ) := by
  have root6 : IsPrimitiveRoot (characterRoot^2) 6 :=
    root_order.pow_of_dvd (by decide : 2 ≠ 0) (by decide)
  have first : χ.1 395 = 1 ↔ (parameter χ).1.val = 0 := by
    rw [←(generator_values χ).1,←pow_zero (characterRoot^2)]
    exact ⟨root6.pow_inj (parameter χ).1.isLt (by decide),fun eq => congrArg _ eq⟩
  have root4 : IsPrimitiveRoot (characterRoot^3) 4 :=
    root_order.pow_of_dvd (by decide : 3 ≠ 0) (by decide)
  have second : χ.1 1184 = 1 ↔ (parameter χ).2.val = 0 := by
    rw [←(generator_values χ).2,←pow_zero (characterRoot^3)]
    exact ⟨root4.pow_inj (parameter χ).2.isLt (by decide),fun eq => congrArg _ eq⟩
  have a := (small_conductors χ).1.trans second
  have b := (small_conductors χ).2.trans first
  have bound := Nat.le_of_dvd (by decide : 0<1379) χ.1.conductor_dvd_level
  have divisors : ∀ k : Fin 1380, k.val ∣ 1379 →
      k.val = 1 ∨ k.val = 7 ∨ k.val = 197 ∨ k.val = 1379 := by decide
  obtain h|h|h|h := divisors ⟨χ.1.conductor,by omega⟩ χ.1.conductor_dvd_level <;>
    change χ.1.conductor = _ at h <;>
    simp only [level,←a,←b,h] <;> decide

/-- Lift a residue at a primitive conductor to a unit modulo 1379,
filling the unused prime components with one. -/
private def liftArg (useSeven usePrime : Bool) (a : ℕ) : ℕ :=
  (197 * (if useSeven then a else 1) + 1183 * (if usePrime then a else 1)) % 1379

private theorem lift_table (b c : Bool) (a : Fin 1379)
    (cop : a.val.Coprime ((if b then 7 else 1) * (if c then 197 else 1))) :
    (liftArg b c a.val).Coprime 1379 ∧
    a.val ≡ liftArg b c a.val [MOD (if b then 7 else 1) * (if c then 197 else 1)] ∧
    (b = true → log7 (liftArg b c a.val) = log7 a.val) ∧
    (c = true → log197 (liftArg b c a.val) = log197 a.val) := by
  let A := if b then a.val else 1
  let C := if c then a.val else 1
  have eq7 : liftArg b c a.val ≡ A [MOD 7] := by
    change (197*A+1183*C)%1379%7=A%7
    rw [Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 1379)]
    simpa only [Nat.ModEq,one_mul,zero_mul,add_zero] using
      (((by decide : 197 ≡ 1 [MOD 7]).mul_right A).add
        ((by decide : 1183 ≡ 0 [MOD 7]).mul_right C))
  have eq197 : liftArg b c a.val ≡ C [MOD 197] := by
    change (197*A+1183*C)%1379%197=C%197
    rw [Nat.mod_mod_of_dvd _ (by decide : 197 ∣ 1379)]
    simpa only [Nat.ModEq,one_mul,zero_mul,zero_add] using
      (((by decide : 197 ≡ 0 [MOD 197]).mul_right A).add
        ((by decide : 1183 ≡ 1 [MOD 197]).mul_right C))
  have first : A.Coprime 7 := by
    by_cases hb : b = true
    · have e := Nat.Coprime.of_dvd_right (dvd_mul_right (if b then 7 else 1) _) cop
      simpa only [A,hb,ite_true] using e
    · simp [A,hb]
  have second : C.Coprime 197 := by
    by_cases hc : c = true
    · have e := Nat.Coprime.of_dvd_right (dvd_mul_left (if c then 197 else 1) _) cop
      simpa only [C,hc,ite_true] using e
    · simp [C,hc]
  refine ⟨?_,?_,?_,?_⟩
  · change (liftArg b c a.val).Coprime (7*197)
    apply Nat.Coprime.mul_right
    · exact eq7.gcd_eq.trans first
    · exact eq197.gcd_eq.trans second
  · cases b <;> cases c
    · simp [Nat.ModEq,Nat.mod_one]
    · simpa [C] using eq197.symm
    · simpa [A] using eq7.symm
    · exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 7 197)).mp
        ⟨eq7.symm,eq197.symm⟩
  · intro hb
    have e : liftArg b c a.val % 7 = a.val % 7 := by simpa [Nat.ModEq,A,hb] using eq7
    simp only [log7,e]
  · intro hc
    have e : liftArg b c a.val % 197 = a.val % 197 := by simpa [Nat.ModEq,C,hc] using eq197
    simp only [log197,e]

/-- Evaluation at the actual conductor, including a residue which fails
to be a unit at the larger level 1379. -/
theorem primitive_value (χ : Character) {a : ℕ} (ha : a < 1379) (hc : a.Coprime χ.1.conductor) :
    χ.1.primitiveCharacter (a : ZMod χ.1.conductor) = characterRoot ^ exponent (parameter χ) a := by
  let p := parameter χ
  let b := decide (p.1.val ≠ 0)
  let c := decide (p.2.val ≠ 0)
  let l := liftArg b c a
  have lev : χ.1.conductor = (if b then 7 else 1) * (if c then 197 else 1) := by
    simp [conductor_eq, level, b, c, p, ite_not]
  obtain ⟨cop, cong, seven, prime⟩ := lift_table b c ⟨a,ha⟩ (lev ▸ hc)
  have lt : l < 1379 := Nat.mod_lt _ (by decide)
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
  have h₁₉₇ : 3*p.2.val*log197 l = 3*p.2.val*log197 a := by
    by_cases h : p.2.val = 0
    · simp [h]
    · rw [show log197 l = _ from prime (by simp [c,h])]
  rw [h₇,h₁₉₇]

theorem sign_value (χ : Character) :
    χ.1 (-1) = (-1:ℂ)^((parameter χ).1.val+(parameter χ).2.val) := by
  have eq := raw_values χ.1 (a:=(-1)) (by simp)
  rw [show log7 (-1:ZMod 1379).val = 3 by decide,
      show log197 (-1:ZMod 1379).val = 98 by decide,
      pow_eq_pow_of_modEq (by decide : 98 ≡ 2 [MOD 4])
        (show (χ.1 1184)^4=1 by rw [← map_pow, show (1184:ZMod 1379)^4=1198 by decide,χ.property]),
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
theorem conductor_product : (∏ χ : Character, χ.1.conductor) = 7^20 * 197^18 := by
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
    (∏ χ ∈ univ.filter (fun χ : Character => χ.1 ≠ 1), Real.sqrt χ.1.conductor) = Real.sqrt (7^20 * 197^18) := by
  have all : (∏ χ : Character, (χ.1.conductor:ℝ)) = 7^20 * 197^18 := by exact_mod_cast conductor_product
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
    Real.sqrt ((7:ℝ)^20 * 197^18) *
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
end Proofs.Beal.Variable1379Parity
