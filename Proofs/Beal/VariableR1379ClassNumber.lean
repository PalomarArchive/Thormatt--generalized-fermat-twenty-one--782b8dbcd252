module

public import Proofs.Beal.VariableR1379Formula
public import Proofs.Beal.VariableR1379Fast
public import Proofs.Beal.VariableR1379Valuation

/-! # The full class number at conductor 1379 is prime to 197 -/

@[expose] public section
namespace Proofs.Beal.VariableR1379ClassNumber
open NumberField

theorem class_number_197 : ¬ 197 ∣ classNumber (CyclotomicField 1379 ℚ) :=
  VariableR1379Valuation.prime_to VariableR1379OrbitUnits.index_prime_to_197
    VariableR1379Fast.nonzero VariableR1379Formula.class_number_formula

#print axioms class_number_197
end Proofs.Beal.VariableR1379ClassNumber
