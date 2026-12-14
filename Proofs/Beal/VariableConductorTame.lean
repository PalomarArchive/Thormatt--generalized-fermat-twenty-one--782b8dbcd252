module

public import Proofs.Beal.VariableConductorFields
public import Proofs.Beal.VariableConductorReal
public import Proofs.Beal.VariableConductorCases
import Mathlib.Tactic

/-! # A single smaller class test when p=2q+1

The tests at conductor p are discharged by cyclic descent. No class
number in a field of degree divisible by q remains in these hypotheses.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorTame
open NumberField VariableMultiples VariableConductorGenerator
open VariableConductorCriterion (Certificate)
open VariableConductorNormData (tau11 tau23)
open VariableConductorCases
open scoped VariableConductorNormData
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]

omit ho in
theorem generator (safe : p=2*q+1) : IsPrimitiveRoot (4:ZMod p) q := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime
  · have nz : (2:ZMod p) ≠ 0 := by
      have h : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by have := hq.out.two_le; omega)
      simpa only [Nat.cast_ofNat,ne_eq] using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
    rw [show (4:ZMod p) = 2^2 by ring,←pow_mul,show 2*q=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one nz
  · intro e
    have h : (↑(3:ℕ):ZMod p) = 0 := by
      norm_num
      linear_combination e
    have := Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff 3 p).mp h)
    have := hq.out.two_le
    omega

variable (C : Certificate p q) (cover : C.Coverage) (safe : p=2*q+1)
variable {ℓ : ℕ} [Fact ℓ.Prime] (N : VariableConductorNormData.Certificate p q ℓ)
include cover safe N

theorem excluded (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsCyclotomicExtension {p*q} ℚ E]
    (classes : ¬ q ∣ classNumber (K E C.range)) : Excluded p q := by
  let B := CyclotomicField p ℚ
  let _ : IsCyclotomicExtension {p} ℚ B := CyclotomicField.isCyclotomicExtension p ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,C.range.odd⟩
  have no := VariableConductorFields.no_inverted E C.range (generator safe) safe N ho.out
    (hq.out.coprime_iff_not_dvd.mpr classes)
  intro a b c nz prim
  exact C.excluded_of_minus cover E no (VariableConductorReal.norm_classes B safe ho.out) nz prim

abbrev smallField (h : VariableAwayFields.Range p q) :
    IntermediateField ℚ (CyclotomicField (p*q) ℚ) := by
  let _ : IsCyclotomicExtension {p*q} ℚ (CyclotomicField (p*q) ℚ) :=
    CyclotomicField.isCyclotomicExtension (p*q) ℚ
  exact base (CyclotomicField (p*q) ℚ) h

theorem excluded_canonical
    (classes : ¬ q ∣ classNumber (smallField C.range)) :
    Excluded p q := by
  let E := CyclotomicField (p*q) ℚ
  let _ : IsCyclotomicExtension {p*q} ℚ E := CyclotomicField.isCyclotomicExtension (p*q) ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField E (S:={p*q})
    ⟨p*q,rfl,C.range.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  intro a b c nz prim
  exact excluded C cover safe N E classes nz prim

omit cover safe N in
theorem eleven_five
    (classes : ¬ 5 ∣ classNumber (smallField cert11.range)) :
    Excluded 11 5 :=
  by
    intro a b c nz prim
    exact excluded_canonical cert11 cover11 (by decide) VariableConductorNormData.cert11 classes nz prim

omit cover safe N in
theorem twenty_three_eleven
    (classes : ¬ 11 ∣ classNumber (smallField cert23.range)) :
    Excluded 23 11 :=
  by
    intro a b c nz prim
    exact excluded_canonical cert23 cover23 (by decide) VariableConductorNormData.cert23 classes nz prim

#print axioms generator
#print axioms excluded
#print axioms excluded_canonical
#print axioms eleven_five
#print axioms twenty_three_eleven
end
end Proofs.Beal.VariableConductorTame
