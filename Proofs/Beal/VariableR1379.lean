module

public import Proofs.Beal.VariableSplitCriterion
public import Proofs.Beal.VariableR1379Split
public import Proofs.Beal.VariableR1379ClassNumber

/-! # The generalized Fermat equation of signature (7,7,197)

All six primitive seventh roots are defined over the field of 197
elements. The split criterion permits this order-one case. A modular
character calculation excludes 197 from the full class number at 1379.
-/

@[expose] public section
namespace Proofs.Beal.VariableR1379

open NumberField VariableMultiples VariableR1379Split
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

noncomputable def certificate : VariableSomeCriterion.Certificate 7 197 where
  range := ⟨by decide,by decide⟩
  slope := VariableR1379Split.slope
  real := VariableR1379Split.real
  layers := VariableR1379Split.layers
  data := VariableR1379Split.data
  lift := VariableR1379Split.lift
  residue := VariableR1379Split.residue

theorem coverage : VariableSplitCriterion.Coverage certificate :=
  .inr VariableR1379Split.shift

theorem branches : VariableTwoSubfields.branchTests 7 197 := by
  let _ : IsCyclotomicExtension {7} ℚ (CyclotomicField 7 ℚ) :=
    CyclotomicField.isCyclotomicExtension 7 ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField 7 ℚ)
    (S := {7}) ⟨7,rfl,by decide⟩
  exact VariableSieveCriterion.of_scalar _ (by decide) VariableR1379Split.scalar

theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^7 + b^7 ≠ c^197 :=
  VariableSplitCriterion.excluded certificate coverage branches
    VariableR1379ClassNumber.class_number_197 nz prim

#print axioms coverage
#print axioms branches

theorem beal {A B C x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (sig : (7 ∣ x ∧ 7 ∣ y ∧ 197 ∣ z) ∨ (197 ∣ x ∧ 7 ∣ y ∧ 7 ∣ z) ∨
      (7 ∣ x ∧ 197 ∣ y ∧ 7 ∣ z))
    (eq : A^x + B^y = C^z) : 1 < Finset.gcd {A, B, C} id :=
  multiples (p := 7) (q := 197) (fun nz prim => integer_excluded nz prim)
    (by decide) ha hb hc sig eq

theorem common_7_197 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^7 + B^7 = C^197) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor (fun nz prim => integer_excluded nz prim) ha hb hc eq

theorem left_7_197 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^197 + B^7 = C^7) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor_left (fun nz prim => integer_excluded nz prim) (by decide) ha hb hc eq

theorem right_7_197 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^7 + B^197 = C^7) : 1 < Finset.gcd {A, B, C} id := by
  rw [Finset.insert_comm]
  exact left_7_197 hb ha hc ((add_comm _ _).trans eq)

#print axioms integer_excluded
#print axioms beal
#print axioms common_7_197
#print axioms left_7_197
#print axioms right_7_197
end Proofs.Beal.VariableR1379
