module

public import Proofs.Beal.VariableR301PlaceRootDigits
import Mathlib.Tactic

/-! # A finite check of the logarithmic derivative of b + dUᵐ -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceCheck
open VariableSplitPlacePack
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

set_option exponentiation.threshold 1000

def radix : ℕ := 2^192
def power (m : ℕ) := (pack radix VariableR301PlaceRootDigits.digits)^m % radix^94

/-- The list starts with a zero, then the Euler derivative of the log.
The zeroth log coefficient is computed separately. -/
def Valid (b d m : ℕ) (s : List ℕ) : Prop :=
  s[0]?.getD 0 = 0 ∧ pack 1 s < 262144 ∧
    ∀ i : Fin 94, (b * s[i.val]?.getD 0 +
      d * digit radix (power m * pack radix s) i.val) % 1849 =
      (i.val * d * digit radix (power m) i.val) % 1849

instance (b d m : ℕ) (s : List ℕ) : Decidable (Valid b d m s) := by
  unfold Valid
  infer_instance

#print axioms Valid

end
end Proofs.Beal.VariableR301PlaceCheck
