module

public import Proofs.Beal.Variable1379Example

/-! # The generalized Fermat equation of signature (197,197,7)

An order-49 extension reduces the class calculation to a degree-24
field. Its seven-primary subgroup has order seven. The three remaining
circular-unit parameters are controlled at the auxiliary prime 27581.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379
open VariableMultiples

/-- No nonzero primitive signed solution exists. -/
theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^197 + b^197 ≠ c^7 := Variable1379Example.excluded nz prim

theorem beal {A B C x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (sig : (197 ∣ x ∧ 197 ∣ y ∧ 7 ∣ z) ∨ (7 ∣ x ∧ 197 ∣ y ∧ 197 ∣ z) ∨
      (197 ∣ x ∧ 7 ∣ y ∧ 197 ∣ z))
    (eq : A^x + B^y = C^z) : 1 < Finset.gcd {A, B, C} id :=
  multiples (p := 197) (q := 7) (fun nz prim => integer_excluded nz prim)
    (by decide) ha hb hc sig eq

theorem common_197_7 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^197 + B^197 = C^7) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor (fun nz prim => integer_excluded nz prim) ha hb hc eq

theorem left_197_7 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^7 + B^197 = C^197) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor_left (fun nz prim => integer_excluded nz prim) (by decide) ha hb hc eq

theorem right_197_7 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^197 + B^7 = C^197) : 1 < Finset.gcd {A, B, C} id := by
  rw [Finset.insert_comm]
  exact left_197_7 hb ha hc ((add_comm _ _).trans eq)

#print axioms integer_excluded
#print axioms beal
#print axioms common_197_7
#print axioms left_197_7
#print axioms right_197_7
end Proofs.Beal.Variable1379
