module

public import Proofs.Beal.VariableBranchCriterion
public import Proofs.Beal.Variable77Data
public import Proofs.Beal.Variable77Sieve
public import Proofs.Beal.Variable77ClassNumber

/-! # The generalized Fermat equation of signature (11,11,7)

The ramified equal slope survives the scalar check modulo 49. Two
reductions at 43 exclude it. The other slopes use the ordinary criterion.
-/

@[expose] public section
namespace Proofs.Beal.Variable77

open NumberField VariableMultiples Variable77Data VariableScalarLift

noncomputable def certificate : VariableBranchCriterion.Certificate 11 7 where
  lt := by decide
  real := Variable77Data.real
  layers := Variable77Data.layers
  data := Variable77Data.data
  lift := Variable77Data.lift
  residue := Variable77Data.residue

theorem sieve {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {11} ℚ B]
    [IsCMField B] {v : B} (hv : IsPrimitiveRoot v 11) : VariableSlopeSieve.Tests hv 7 where
  coprime := by decide
  diagonal := by unfold EqualException; decide +kernel
  axis := fun h => (show ¬AxisException 11 7 by unfold AxisException; decide +kernel) h |>.elim
  ramified := by
    intro _
    refine ⟨2,3,by decide,?_⟩
    intro a b u hab hs power
    apply Variable77Sieve.exclude hv hab (u := u)
    · simpa using hs
    · simpa using power

/-- No nonzero primitive signed solution exists. -/
theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^11 + b^11 ≠ c^7 :=
  certificate.excluded inverts (fun hv => sieve hv) Variable77ClassNumber.class_number_sevens nz prim

#print axioms sieve
theorem beal {A B C x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (sig : (11 ∣ x ∧ 11 ∣ y ∧ 7 ∣ z) ∨ (7 ∣ x ∧ 11 ∣ y ∧ 11 ∣ z) ∨
      (11 ∣ x ∧ 7 ∣ y ∧ 11 ∣ z))
    (eq : A^x + B^y = C^z) : 1 < Finset.gcd {A, B, C} id :=
  multiples (p := 11) (q := 7) (fun nz prim => integer_excluded nz prim)
    (by decide) ha hb hc sig eq

theorem common_11_7 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^11 + B^11 = C^7) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor (fun nz prim => integer_excluded nz prim) ha hb hc eq

theorem left_11_7 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^7 + B^11 = C^11) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor_left (fun nz prim => integer_excluded nz prim) (by decide) ha hb hc eq

theorem right_11_7 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^11 + B^7 = C^11) : 1 < Finset.gcd {A, B, C} id := by
  rw [Finset.insert_comm]
  exact left_11_7 hb ha hc ((add_comm _ _).trans eq)

#print axioms integer_excluded
#print axioms beal
#print axioms common_11_7
#print axioms left_11_7
#print axioms right_11_7
end Proofs.Beal.Variable77
