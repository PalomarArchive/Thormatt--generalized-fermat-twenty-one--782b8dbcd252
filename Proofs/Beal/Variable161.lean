module

public import Proofs.Beal.VariableSieveCriterion
public import Proofs.Beal.Variable161Data
public import Proofs.Beal.Variable161ClassNumber

/-! # The generalized Fermat equation of signature (23,23,7)

The unit and local certificates use the ordinary scalar conditions.
The conductor-161 class calculation discharges the global hypothesis.
-/

@[expose] public section
namespace Proofs.Beal.Variable161

open NumberField VariableMultiples Variable161Data

noncomputable def certificate : VariableAwayCriterion.Certificate 23 7 :=
  VariableAwayCriterion.of_previous (by decide)
    ⟨by decide,Variable161Data.real,layers,data,lift,residue⟩

theorem even_order : Even (orderOf (7 : ZMod 23)) :=
  (VariableSieveCriterion.inverts_iff_even certificate.range).mp inverts

/-- No nonzero primitive signed solution exists. -/
theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^23 + b^23 ≠ c^7 :=
  VariableSieveCriterion.excluded certificate even_order
    (fun hv => VariableSieveCriterion.of_scalar hv (by decide) scalar)
    Variable161ClassNumber.class_number_sevens nz prim

#print axioms even_order
theorem beal {A B C x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (sig : (23 ∣ x ∧ 23 ∣ y ∧ 7 ∣ z) ∨ (7 ∣ x ∧ 23 ∣ y ∧ 23 ∣ z) ∨
      (23 ∣ x ∧ 7 ∣ y ∧ 23 ∣ z))
    (eq : A^x + B^y = C^z) : 1 < Finset.gcd {A, B, C} id :=
  multiples (p := 23) (q := 7) (fun nz prim => integer_excluded nz prim)
    (by decide) ha hb hc sig eq

theorem common_23_7 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^23 + B^23 = C^7) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor (fun nz prim => integer_excluded nz prim) ha hb hc eq

theorem left_23_7 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^7 + B^23 = C^23) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor_left (fun nz prim => integer_excluded nz prim) (by decide) ha hb hc eq

theorem right_23_7 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^23 + B^7 = C^23) : 1 < Finset.gcd {A, B, C} id := by
  rw [Finset.insert_comm]
  exact left_23_7 hb ha hc ((add_comm _ _).trans eq)

#print axioms integer_excluded
#print axioms beal
#print axioms common_23_7
#print axioms left_23_7
#print axioms right_23_7
end Proofs.Beal.Variable161
