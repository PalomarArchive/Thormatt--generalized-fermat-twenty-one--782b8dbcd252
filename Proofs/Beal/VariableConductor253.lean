module

public import Proofs.Beal.VariableConductorEstimates
import Mathlib.Tactic

/-! # Signed primitive exclusion for (23,23,11) by conductor descent

The only hypotheses on signed integer bases are nonvanishing and primitivity.
The positive-base corollaries include all three positions of the exceptional
exponent and all independent multiples.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductor253
open NumberField VariableConductorCases VariableMultiples
open scoped VariableConductorNormData
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^23 + b^23 ≠ c^11 := by
  let E := CyclotomicField (23*11) ℚ
  let _ : IsCyclotomicExtension {23*11} ℚ E :=
    CyclotomicField.isCyclotomicExtension (23*11) ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField E (S:={23*11}) ⟨23*11,rfl,by decide⟩
  exact VariableConductorTwo.case253 E
    (VariableConductorEstimates.tests E cert23.range (by decide)) nz prim

theorem beal {A B C x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (sig : (23 ∣ x ∧ 23 ∣ y ∧ 11 ∣ z) ∨ (11 ∣ x ∧ 23 ∣ y ∧ 23 ∣ z) ∨
      (23 ∣ x ∧ 11 ∣ y ∧ 23 ∣ z))
    (eq : A^x + B^y = C^z) : 1 < Finset.gcd {A, B, C} id :=
  multiples (p := 23) (q := 11) (fun nz prim => integer_excluded nz prim)
    (by decide) ha hb hc sig eq

theorem common_23_11 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^23 + B^23 = C^11) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor (fun nz prim => integer_excluded nz prim) ha hb hc eq

theorem left_23_11 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^11 + B^23 = C^23) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor_left (fun nz prim => integer_excluded nz prim) (by decide) ha hb hc eq

theorem right_23_11 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^23 + B^11 = C^23) : 1 < Finset.gcd {A, B, C} id := by
  rw [Finset.insert_comm]
  exact left_23_11 hb ha hc ((add_comm _ _).trans eq)

#print axioms integer_excluded
#print axioms beal
#print axioms common_23_11
#print axioms left_23_11
#print axioms right_23_11
end Proofs.Beal.VariableConductor253
