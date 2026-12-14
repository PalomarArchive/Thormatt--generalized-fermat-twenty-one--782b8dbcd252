module

public import Proofs.Beal.VariableR301Residue
public import Proofs.Beal.VariableMultiples

/-! # The generalized Fermat equation of signature (7,7,43)

At the two surviving characters, the cyclic difference projects to one
target. The signed local residues are nonzero for both characters.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301

open VariableMultiples
open scoped VariableR301GlobalField
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^7 + b^7 ≠ c^43 := by
  intro eq
  exact VariableR301DefectDescent.integer_excluded VariableR301Residue.both.1
    VariableR301Residue.both.2 nz prim eq

theorem beal {A B C x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (sig : (7 ∣ x ∧ 7 ∣ y ∧ 43 ∣ z) ∨ (43 ∣ x ∧ 7 ∣ y ∧ 7 ∣ z) ∨
      (7 ∣ x ∧ 43 ∣ y ∧ 7 ∣ z))
    (eq : A^x + B^y = C^z) : 1 < Finset.gcd {A, B, C} id :=
  multiples (p := 7) (q := 43) (fun nz prim => integer_excluded nz prim)
    (by decide) ha hb hc sig eq

theorem common_7_43 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^7 + B^7 = C^43) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor (fun nz prim => integer_excluded nz prim) ha hb hc eq

theorem left_7_43 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^43 + B^7 = C^7) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor_left (fun nz prim => integer_excluded nz prim) (by decide) ha hb hc eq

theorem right_7_43 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^7 + B^43 = C^7) : 1 < Finset.gcd {A, B, C} id := by
  rw [Finset.insert_comm]
  exact left_7_43 hb ha hc ((add_comm _ _).trans eq)

#print axioms integer_excluded
#print axioms beal
#print axioms common_7_43
#print axioms left_7_43
#print axioms right_7_43
end Proofs.Beal.VariableR301
