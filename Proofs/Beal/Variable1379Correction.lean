module

public import Proofs.Beal.Variable1379Field
public import Proofs.Beal.SeventeenLogDistribution
import Mathlib.Tactic

/-! # Logarithms for the degree twenty-four field at conductor 1379

The contribution from 1 + ζ₇ is counted once per Sylow orbit. The
other two factors are norms and are counted once per element.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Correction
open Finset DirichletCharacter ZMod
open Variable1379Field
open SeventeenLogDistribution
open scoped Classical
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000

def correctedLog (χ : Character) : ℂ :=
  ∑ j, χ.1 j * ((Real.log ‖1 - stdAddChar j‖ : ℂ) +
    Real.log ‖1 + (stdAddChar j)^7‖ + (Real.log ‖1 + (stdAddChar j)^197‖ : ℂ)/49)

end
end Proofs.Beal.Variable1379Correction
