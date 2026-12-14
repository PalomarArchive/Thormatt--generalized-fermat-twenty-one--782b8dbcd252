module

public import Proofs.Beal.VariableConductorFourClass
import Mathlib.Tactic

/-! # Signed primitive exclusion for (11,11,5) by conductor descent

The only hypotheses on signed integer bases are nonvanishing and primitivity.
The positive-base corollaries include all three positions of the exceptional
exponent and all independent multiples.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductor55
open NumberField VariableConductorCases VariableMultiples
open scoped VariableConductorNormData
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^11 + b^11 ≠ c^5 := by
  let E := CyclotomicField (11*5) ℚ
  let _ : IsCyclotomicExtension {11*5} ℚ E :=
    CyclotomicField.isCyclotomicExtension (11*5) ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField E (S:={11*5}) ⟨11*5,rfl,by decide⟩
  exact VariableConductorTwo.case55 E
    (VariableConductorFourClass.tests E cert11.range (by decide)) nz prim

theorem beal {A B C x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (sig : (11 ∣ x ∧ 11 ∣ y ∧ 5 ∣ z) ∨ (5 ∣ x ∧ 11 ∣ y ∧ 11 ∣ z) ∨
      (11 ∣ x ∧ 5 ∣ y ∧ 11 ∣ z))
    (eq : A^x + B^y = C^z) : 1 < Finset.gcd {A, B, C} id :=
  multiples (p := 11) (q := 5) (fun nz prim => integer_excluded nz prim)
    (by decide) ha hb hc sig eq

theorem common_11_5 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^11 + B^11 = C^5) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor (fun nz prim => integer_excluded nz prim) ha hb hc eq

theorem left_11_5 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^5 + B^11 = C^11) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor_left (fun nz prim => integer_excluded nz prim) (by decide) ha hb hc eq

theorem right_11_5 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^11 + B^5 = C^11) : 1 < Finset.gcd {A, B, C} id := by
  rw [Finset.insert_comm]
  exact left_11_5 hb ha hc ((add_comm _ _).trans eq)

#print axioms integer_excluded
#print axioms beal
#print axioms common_11_5
#print axioms left_11_5
#print axioms right_11_5
end Proofs.Beal.VariableConductor55
