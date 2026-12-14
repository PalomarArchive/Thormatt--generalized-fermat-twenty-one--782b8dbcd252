module

public import Proofs.Beal.VariableConductorSplitCriterion
public import Proofs.Beal.Variable203ClassNumber
public import Proofs.Beal.Variable203Examples
public import Proofs.Beal.Variable203Digits

/-! # The generalized Fermat equation of signature (29,29,7)

Seven divides 28 exactly once and has odd order modulo 29.
Use the split conductor criterion, the positive-diagonal sieve at 463,
and the class calculation in the degree-24 fixed field.
-/

@[expose] public section
namespace Proofs.Beal.Variable203

open NumberField VariableMultiples Variable203Examples Variable203Digits
open Variable203Field (E)
open scoped Variable203Field

noncomputable def certificate : VariableConductorCriterion.Certificate 29 7 where
  dvd := by decide
  exact_dvd := by decide
  sieve := sieve29
  real := real29
  layers := layers29
  axis := axis29
  axisLift := axisLift29
  axisCheck := axisCheck29
  ram := ram29
  ramLift := ramLift29

theorem coverage : certificate.Coverage := .inr ⟨axisShift29, ramAll29⟩

/-- No nonzero primitive signed solution exists. -/
theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^29 + b^29 ≠ c^7 := by
  let _ : IsCyclotomicExtension {29} ℚ (CyclotomicField 29 ℚ) :=
    CyclotomicField.isCyclotomicExtension 29 ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField 29 ℚ) (S := {29})
    ⟨29,rfl,by decide⟩
  let _ := IsCyclotomicExtension.Rat.isCMField E (S := {203}) ⟨203,rfl,by decide⟩
  exact certificate.excluded_of_minus coverage E (K := CyclotomicField 29 ℚ)
    Variable203ClassNumber.no_inverted Variable203ClassNumber.norm_classes nz prim

#print axioms coverage

theorem beal {A B C x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (sig : (29 ∣ x ∧ 29 ∣ y ∧ 7 ∣ z) ∨ (7 ∣ x ∧ 29 ∣ y ∧ 29 ∣ z) ∨
      (29 ∣ x ∧ 7 ∣ y ∧ 29 ∣ z))
    (eq : A^x + B^y = C^z) : 1 < Finset.gcd {A, B, C} id :=
  multiples (p := 29) (q := 7) (fun nz prim => integer_excluded nz prim)
    (by decide) ha hb hc sig eq

theorem common_29_7 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^29 + B^29 = C^7) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor (fun nz prim => integer_excluded nz prim) ha hb hc eq

theorem left_29_7 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^7 + B^29 = C^29) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor_left (fun nz prim => integer_excluded nz prim) (by decide) ha hb hc eq

theorem right_29_7 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^29 + B^7 = C^29) : 1 < Finset.gcd {A, B, C} id := by
  rw [Finset.insert_comm]
  exact left_29_7 hb ha hc ((add_comm _ _).trans eq)

#print axioms integer_excluded
#print axioms beal
#print axioms common_29_7
#print axioms left_29_7
#print axioms right_29_7
end Proofs.Beal.Variable203
