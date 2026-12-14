module

public import Proofs.Beal.VariableSplitCriterion
public import Proofs.Beal.VariableSplitExample
public import Proofs.Beal.VariableSplitSieve77
public import Proofs.Beal.Variable77Eleven

/-! # A split exclusion of signature (7,7,11)

The residue order is three. The ordinary ramified scalar test fails.
The cyclic branch calculation and a power obstruction at 419 allow
the exclusion in this case.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplit77

open NumberField VariableMultiples VariableSplitExample
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

noncomputable def certificate : VariableSomeCriterion.Certificate 7 11 where
  range := ⟨by decide,by decide⟩
  slope := VariableSplitExample.slope
  real := VariableSplitExample.real
  layers := VariableSplitExample.layers
  data := VariableSplitExample.data
  lift := VariableSplitExample.lift
  residue := VariableSplitExample.residue

theorem coverage : VariableSplitCriterion.Coverage certificate :=
  .inr VariableSplitExample.shift

theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^7 + b^7 ≠ c^11 :=
  VariableSplitCriterion.excluded certificate coverage VariableSplitSieve77.branches
    Variable77Eleven.class_number_elevens nz prim

#print axioms coverage

theorem beal {A B C x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (sig : (7 ∣ x ∧ 7 ∣ y ∧ 11 ∣ z) ∨ (11 ∣ x ∧ 7 ∣ y ∧ 7 ∣ z) ∨
      (7 ∣ x ∧ 11 ∣ y ∧ 7 ∣ z))
    (eq : A^x + B^y = C^z) : 1 < Finset.gcd {A, B, C} id :=
  multiples (p := 7) (q := 11) (fun nz prim => integer_excluded nz prim)
    (by decide) ha hb hc sig eq

theorem common_7_11 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^7 + B^7 = C^11) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor (fun nz prim => integer_excluded nz prim) ha hb hc eq

theorem left_7_11 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^11 + B^7 = C^7) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor_left (fun nz prim => integer_excluded nz prim) (by decide) ha hb hc eq

theorem right_7_11 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^7 + B^11 = C^7) : 1 < Finset.gcd {A, B, C} id := by
  rw [Finset.insert_comm]
  exact left_7_11 hb ha hc ((add_comm _ _).trans eq)

#print axioms integer_excluded
#print axioms beal
#print axioms common_7_11
#print axioms left_7_11
#print axioms right_7_11
end Proofs.Beal.VariableSplit77
