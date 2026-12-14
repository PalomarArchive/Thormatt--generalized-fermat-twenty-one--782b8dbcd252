module

public import Proofs.Beal.VariableR1379Pair
public import Proofs.Beal.Variable497Transport
import Mathlib.Tactic

/-! # A specialization of the 588th roots above 197

Multiply the cube root ω² = ω − 1 by 2 of order 196.
The kernel checks the period and the unit tests for all proper divisors.
-/

@[expose] public section
namespace Proofs.Beal.VariableR1379Specialize
open VariableR1379Pair Variable497Transport
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

def root : Pair := (195,2)

theorem place : Place 588 (ev root) where
  period := by rw [←ev_pow,show VariableR1379Pair.pow root 588 = (1,0) by decide +kernel,ev_one]
  lower := by
    have test : ∀ d ∈ (588:ℕ).divisors.erase 588, good (VariableR1379Pair.pow root d) :=
      by decide +kernel
    intro d hd
    rw [←ev_pow]
    exact unit _ (test d hd)

#print axioms place
end Proofs.Beal.VariableR1379Specialize
