module

public import Proofs.Beal.Variable497Formula
public import Proofs.Beal.Variable497Numerators
public import Proofs.Beal.Variable497Valuation

/-! # The full class number at conductor 497 is prime to 71 -/

@[expose] public section
namespace Proofs.Beal.Variable497ClassNumber
open NumberField

theorem class_number_seventy_one : ¬ 71 ∣ classNumber (CyclotomicField 497 ℚ) :=
  Variable497Valuation.prime_to Variable497OrbitUnits.index_prime_to_seventy_one
    Variable497Numerators.nonzero Variable497Formula.class_number_formula

#print axioms class_number_seventy_one
end Proofs.Beal.Variable497ClassNumber
