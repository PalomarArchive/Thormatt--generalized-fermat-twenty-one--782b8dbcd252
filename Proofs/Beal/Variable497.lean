module

public import Proofs.Beal.VariableSplitCriterion
public import Proofs.Beal.Variable497Split
public import Proofs.Beal.Variable497ClassNumber

/-! # The generalized Fermat equation of signature (7,7,71)

All six primitive seventh roots are defined over the field of 71
elements. The split criterion permits this order-one case. A modular
character calculation excludes 71 from the full class number at 497.
-/

@[expose] public section
namespace Proofs.Beal.Variable497

open NumberField VariableMultiples Variable497Split
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

noncomputable def certificate : VariableSomeCriterion.Certificate 7 71 where
  range := ⟨by decide,by decide⟩
  slope := Variable497Split.slope
  real := Variable497Split.real
  layers := Variable497Split.layers
  data := Variable497Split.data
  lift := Variable497Split.lift
  residue := Variable497Split.residue

theorem coverage : VariableSplitCriterion.Coverage certificate :=
  .inr Variable497Split.shift

theorem branches : VariableTwoSubfields.branchTests 7 71 := by
  let _ : IsCyclotomicExtension {7} ℚ (CyclotomicField 7 ℚ) :=
    CyclotomicField.isCyclotomicExtension 7 ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField 7 ℚ)
    (S := {7}) ⟨7,rfl,by decide⟩
  exact VariableSieveCriterion.of_scalar _ (by decide) Variable497Split.scalar

theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^7 + b^7 ≠ c^71 :=
  VariableSplitCriterion.excluded certificate coverage branches
    Variable497ClassNumber.class_number_seventy_one nz prim

#print axioms coverage
#print axioms branches

theorem beal {A B C x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (sig : (7 ∣ x ∧ 7 ∣ y ∧ 71 ∣ z) ∨ (71 ∣ x ∧ 7 ∣ y ∧ 7 ∣ z) ∨
      (7 ∣ x ∧ 71 ∣ y ∧ 7 ∣ z))
    (eq : A^x + B^y = C^z) : 1 < Finset.gcd {A, B, C} id :=
  multiples (p := 7) (q := 71) (fun nz prim => integer_excluded nz prim)
    (by decide) ha hb hc sig eq

theorem common_7_71 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^7 + B^7 = C^71) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor (fun nz prim => integer_excluded nz prim) ha hb hc eq

theorem left_7_71 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^71 + B^7 = C^7) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor_left (fun nz prim => integer_excluded nz prim) (by decide) ha hb hc eq

theorem right_7_71 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^7 + B^71 = C^7) : 1 < Finset.gcd {A, B, C} id := by
  rw [Finset.insert_comm]
  exact left_7_71 hb ha hc ((add_comm _ _).trans eq)

#print axioms integer_excluded
#print axioms beal
#print axioms common_7_71
#print axioms left_7_71
#print axioms right_7_71
end Proofs.Beal.Variable497
