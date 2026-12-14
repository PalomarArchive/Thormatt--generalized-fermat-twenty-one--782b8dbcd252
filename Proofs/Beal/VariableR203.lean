module

public import Proofs.Beal.VariableSplitDepthDescent
public import Proofs.Beal.VariableSplitSevenPoints
public import Proofs.Beal.VariableMultiples

/-! # The generalized Fermat equation of signature (7,7,29)

The first local tests leave a possible nontrivial character. At its only
possible depth the two specified embeddings admit double division, contrary
to the signed obstruction over the radical extension.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203

open VariableMultiples
open scoped VariableSplitSevenClass
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^7 + b^7 ≠ c^29 := by
  intro eq
  obtain ⟨br,P,P₀,g⟩ := VariableSplitSevenPoints.global nz prim eq
  exact VariableSplitDepthDescent.excluded g

theorem beal {A B C x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (sig : (7 ∣ x ∧ 7 ∣ y ∧ 29 ∣ z) ∨ (29 ∣ x ∧ 7 ∣ y ∧ 7 ∣ z) ∨
      (7 ∣ x ∧ 29 ∣ y ∧ 7 ∣ z))
    (eq : A^x + B^y = C^z) : 1 < Finset.gcd {A, B, C} id :=
  multiples (p := 7) (q := 29) (fun nz prim => integer_excluded nz prim)
    (by decide) ha hb hc sig eq

theorem common_7_29 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^7 + B^7 = C^29) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor (fun nz prim => integer_excluded nz prim) ha hb hc eq

theorem left_7_29 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^29 + B^7 = C^7) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor_left (fun nz prim => integer_excluded nz prim) (by decide) ha hb hc eq

theorem right_7_29 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^7 + B^29 = C^7) : 1 < Finset.gcd {A, B, C} id := by
  rw [Finset.insert_comm]
  exact left_7_29 hb ha hc ((add_comm _ _).trans eq)

#print axioms integer_excluded
#print axioms beal
#print axioms common_7_29
#print axioms left_7_29
#print axioms right_7_29
end Proofs.Beal.VariableR203
