module

public import Proofs.Beal.VariableSieveCriterion
public import Proofs.Beal.Variable187Data
public import Proofs.Beal.Variable187ClassNumber

/-! # The generalized Fermat equation of signature (17,17,11)

The unit and local certificates use the ordinary scalar conditions.
The conductor-187 class calculation discharges the global hypothesis.
-/

@[expose] public section
namespace Proofs.Beal.Variable187

open NumberField VariableMultiples Variable187Data

noncomputable def certificate : VariableAwayCriterion.Certificate 17 11 :=
  VariableAwayCriterion.of_previous (by decide)
    ⟨by decide,Variable187Data.real,layers,data,lift,residue⟩

theorem even_order : Even (orderOf (11 : ZMod 17)) :=
  (VariableSieveCriterion.inverts_iff_even certificate.range).mp inverts

/-- No nonzero primitive signed solution exists. -/
theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^17 + b^17 ≠ c^11 :=
  VariableSieveCriterion.excluded certificate even_order
    (fun hv => VariableSieveCriterion.of_scalar hv (by decide) scalar)
    Variable187ClassNumber.class_number_elevens nz prim

#print axioms even_order
theorem beal {A B C x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (sig : (17 ∣ x ∧ 17 ∣ y ∧ 11 ∣ z) ∨ (11 ∣ x ∧ 17 ∣ y ∧ 17 ∣ z) ∨
      (17 ∣ x ∧ 11 ∣ y ∧ 17 ∣ z))
    (eq : A^x + B^y = C^z) : 1 < Finset.gcd {A, B, C} id :=
  multiples (p := 17) (q := 11) (fun nz prim => integer_excluded nz prim)
    (by decide) ha hb hc sig eq

theorem common_17_11 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^17 + B^17 = C^11) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor (fun nz prim => integer_excluded nz prim) ha hb hc eq

theorem left_17_11 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^11 + B^17 = C^17) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor_left (fun nz prim => integer_excluded nz prim) (by decide) ha hb hc eq

theorem right_17_11 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^17 + B^11 = C^17) : 1 < Finset.gcd {A, B, C} id := by
  rw [Finset.insert_comm]
  exact left_17_11 hb ha hc ((add_comm _ _).trans eq)

#print axioms integer_excluded
#print axioms beal
#print axioms common_17_11
#print axioms left_17_11
#print axioms right_17_11
end Proofs.Beal.Variable187
