module

public import Proofs.Beal.VariableSplitCriterion
public import Proofs.Beal.VariableSplitExample161
public import Proofs.Beal.Variable161TwentyThree

/-! # A split exclusion of signature (7,7,23)

The residue order is three and all scalar tests pass. The finite
checks include eleven odd derivative layers. The class-number
argument uses the rank-65 reduction at 1289.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplit161

open NumberField VariableMultiples VariableSplitExample161
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

noncomputable def certificate : VariableSomeCriterion.Certificate 7 23 where
  range := ⟨by decide,by decide⟩
  slope := VariableSplitExample161.slope
  real := VariableSplitExample161.real
  layers := VariableSplitExample161.layers
  data := VariableSplitExample161.data
  lift := VariableSplitExample161.lift
  residue := VariableSplitExample161.residue

theorem coverage : VariableSplitCriterion.Coverage certificate :=
  .inr VariableSplitExample161.shift

theorem branches : VariableTwoSubfields.branchTests 7 23 := by
  let _ : IsCyclotomicExtension {7} ℚ (CyclotomicField 7 ℚ) :=
    CyclotomicField.isCyclotomicExtension 7 ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField 7 ℚ)
    (S := {7}) ⟨7,rfl,by decide⟩
  exact VariableSieveCriterion.of_scalar _ (by decide) VariableSplitExample161.scalar

theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^7 + b^7 ≠ c^23 :=
  VariableSplitCriterion.excluded certificate coverage branches
    Variable161TwentyThree.class_number_twenty_threes nz prim

#print axioms coverage
#print axioms branches

theorem beal {A B C x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (sig : (7 ∣ x ∧ 7 ∣ y ∧ 23 ∣ z) ∨ (23 ∣ x ∧ 7 ∣ y ∧ 7 ∣ z) ∨
      (7 ∣ x ∧ 23 ∣ y ∧ 7 ∣ z))
    (eq : A^x + B^y = C^z) : 1 < Finset.gcd {A, B, C} id :=
  multiples (p := 7) (q := 23) (fun nz prim => integer_excluded nz prim)
    (by decide) ha hb hc sig eq

theorem common_7_23 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^7 + B^7 = C^23) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor (fun nz prim => integer_excluded nz prim) ha hb hc eq

theorem left_7_23 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^23 + B^7 = C^7) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor_left (fun nz prim => integer_excluded nz prim) (by decide) ha hb hc eq

theorem right_7_23 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^7 + B^23 = C^7) : 1 < Finset.gcd {A, B, C} id := by
  rw [Finset.insert_comm]
  exact left_7_23 hb ha hc ((add_comm _ _).trans eq)

#print axioms integer_excluded
#print axioms beal
#print axioms common_7_23
#print axioms left_7_23
#print axioms right_7_23
end Proofs.Beal.VariableSplit161
