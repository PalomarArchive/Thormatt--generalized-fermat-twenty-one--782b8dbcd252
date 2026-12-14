module

public import Proofs.Beal.VariableAwayCriterion
public import Proofs.Beal.VariableReverse143Data
public import Proofs.Beal.Variable143Thirteen

/-! # The generalized Fermat equation of signature (11,11,13)

The conductor prime is smaller than the right exponent. We check two
folded coefficients at every slope modulo 169.
-/

@[expose] public section
namespace Proofs.Beal.VariableReverse143

open NumberField VariableMultiples VariableReverse143Data
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

theorem slope : VariableAwaySlope.Sound 11 13 :=
  VariableAwaySlope.of_check (by decide) (by decide) (indices := [0,1]) (by decide +kernel)

noncomputable def certificate : VariableAwayCriterion.Certificate 11 13 where
  range := ⟨by decide,by decide⟩
  slope := slope
  real := VariableReverse143Data.real
  layers := VariableReverse143Data.layers
  data := VariableReverse143Data.data
  lift := VariableReverse143Data.lift
  residue := VariableReverse143Data.residue

/-- No nonzero primitive signed solution exists. -/
theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^11 + b^11 ≠ c^13 :=
  certificate.excluded inverts
    (fun hv => VariableAwayCriterion.of_scalar hv (by decide) scalar)
    Variable143Thirteen.class_number_thirteens nz prim

#print axioms slope
theorem beal {A B C x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (sig : (11 ∣ x ∧ 11 ∣ y ∧ 13 ∣ z) ∨ (13 ∣ x ∧ 11 ∣ y ∧ 11 ∣ z) ∨
      (11 ∣ x ∧ 13 ∣ y ∧ 11 ∣ z))
    (eq : A^x + B^y = C^z) : 1 < Finset.gcd {A, B, C} id :=
  multiples (p := 11) (q := 13) (fun nz prim => integer_excluded nz prim)
    (by decide) ha hb hc sig eq

theorem common_11_13 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^11 + B^11 = C^13) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor (fun nz prim => integer_excluded nz prim) ha hb hc eq

theorem left_11_13 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^13 + B^11 = C^11) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor_left (fun nz prim => integer_excluded nz prim) (by decide) ha hb hc eq

theorem right_11_13 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^11 + B^13 = C^11) : 1 < Finset.gcd {A, B, C} id := by
  rw [Finset.insert_comm]
  exact left_11_13 hb ha hc ((add_comm _ _).trans eq)

#print axioms integer_excluded
#print axioms beal
#print axioms common_11_13
#print axioms left_11_13
#print axioms right_11_13
end Proofs.Beal.VariableReverse143
