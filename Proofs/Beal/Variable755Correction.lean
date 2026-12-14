module

public import Proofs.Beal.Variable755Field
public import Proofs.Beal.SeventeenLogDistribution
import Mathlib.Tactic

/-! # Logarithms for the degree twenty-four field at conductor 755

The contribution from 1 + ζ₅ is counted once per Sylow orbit. The
other two factors are norms and are counted once per element.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Correction
open Finset DirichletCharacter ZMod
open Variable755Field
open SeventeenLogDistribution
open scoped Classical
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000

def correctedLog (χ : Character) : ℂ :=
  ∑ j, χ.1 j * ((Real.log ‖1 - stdAddChar j‖ : ℂ) +
    Real.log ‖1 + (stdAddChar j)^5‖ + (Real.log ‖1 + (stdAddChar j)^151‖ : ℂ)/25)

end
end Proofs.Beal.Variable755Correction
