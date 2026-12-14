module

public import Proofs.Beal.VariableJoint221
public import Proofs.Beal.Variable221ClassNumber

/-! # The generalized Fermat equation of signature (17,17,13)

Combine the four-place descent with the class number calculation at
conductor 221. The signed theorem gives all three placements and their
exponent multiples over the natural numbers.
-/

@[expose] public section
namespace Proofs.Beal.Variable221

open VariableMultiples

/-- No nonzero primitive signed solution exists. -/
theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^17 + b^17 ≠ c^13 :=
  VariableJoint221.integer_excluded_of_bound Variable221ClassNumber.class_bound nz prim

theorem beal {A B C x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (sig : (17 ∣ x ∧ 17 ∣ y ∧ 13 ∣ z) ∨ (13 ∣ x ∧ 17 ∣ y ∧ 17 ∣ z) ∨
      (17 ∣ x ∧ 13 ∣ y ∧ 17 ∣ z))
    (eq : A^x + B^y = C^z) : 1 < Finset.gcd {A, B, C} id :=
  multiples (p := 17) (q := 13) (fun nz prim => integer_excluded nz prim)
    (by decide) ha hb hc sig eq

theorem common_17_13 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^17 + B^17 = C^13) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor (fun nz prim => integer_excluded nz prim) ha hb hc eq

theorem left_17_13 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^13 + B^17 = C^17) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor_left (fun nz prim => integer_excluded nz prim) (by decide) ha hb hc eq

theorem right_17_13 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^17 + B^13 = C^17) : 1 < Finset.gcd {A, B, C} id := by
  rw [Finset.insert_comm]
  exact left_17_13 hb ha hc ((add_comm _ _).trans eq)

#print axioms integer_excluded
#print axioms beal
#print axioms common_17_13
#print axioms left_17_13
#print axioms right_17_13
end Proofs.Beal.Variable221
