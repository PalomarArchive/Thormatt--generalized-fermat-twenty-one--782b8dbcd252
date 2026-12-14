module

public import Proofs.Beal.VariableSieveCriterion
public import Proofs.Beal.Variable611Data
public import Proofs.Beal.Variable611Rank
public import Proofs.Beal.Variable611ClassNumber

/-! # The generalized Fermat equation of signature (47,47,13)

The unit and local certificates use the ordinary scalar conditions.
The conductor-611 class calculation discharges the global hypothesis.
-/

@[expose] public section
namespace Proofs.Beal.Variable611

open NumberField VariableMultiples Variable611Data Variable611Rank

noncomputable def certificate : VariableAwayCriterion.Certificate 47 13 :=
  VariableAwayCriterion.of_previous (by decide)
    ⟨by decide,Variable611Rank.real,layers,data,lift,residue⟩

theorem even_order : Even (orderOf (13 : ZMod 47)) :=
  (VariableSieveCriterion.inverts_iff_even certificate.range).mp inverts

/-- No nonzero primitive signed solution exists. -/
theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^47 + b^47 ≠ c^13 :=
  VariableSieveCriterion.excluded certificate even_order
    (fun hv => VariableSieveCriterion.of_scalar hv (by decide) scalar)
    Variable611ClassNumber.class_number_thirteens nz prim

#print axioms even_order
theorem beal {A B C x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (sig : (47 ∣ x ∧ 47 ∣ y ∧ 13 ∣ z) ∨ (13 ∣ x ∧ 47 ∣ y ∧ 47 ∣ z) ∨
      (47 ∣ x ∧ 13 ∣ y ∧ 47 ∣ z))
    (eq : A^x + B^y = C^z) : 1 < Finset.gcd {A, B, C} id :=
  multiples (p := 47) (q := 13) (fun nz prim => integer_excluded nz prim)
    (by decide) ha hb hc sig eq

theorem common_47_13 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^47 + B^47 = C^13) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor (fun nz prim => integer_excluded nz prim) ha hb hc eq

theorem left_47_13 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^13 + B^47 = C^47) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor_left (fun nz prim => integer_excluded nz prim) (by decide) ha hb hc eq

theorem right_47_13 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^47 + B^13 = C^47) : 1 < Finset.gcd {A, B, C} id := by
  rw [Finset.insert_comm]
  exact left_47_13 hb ha hc ((add_comm _ _).trans eq)

#print axioms integer_excluded
#print axioms beal
#print axioms common_47_13
#print axioms left_47_13
#print axioms right_47_13
end Proofs.Beal.Variable611
