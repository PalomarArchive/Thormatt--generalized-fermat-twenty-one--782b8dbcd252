module

public import Proofs.Beal.VariableOrbitSemiprime
public import Proofs.Beal.VariableOrbitValuation
public import Proofs.Beal.VariableR301CharacterProducts
import Mathlib.Tactic

/-! # Exact 43-part of the class number of the cyclotomic field of conductor 301 -/

@[expose] public section
namespace Proofs.Beal.VariableR301ClassNumber
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableOrbitUnits VariableR301Orbit
open VariableR301Products (r evenFactor)
open VariableR301CharacterProducts (odd even)
open scoped Classical
set_option maxRecDepth 16000

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 43) := ⟨by decide⟩

theorem identity : evenFactor * classNumber (E 301) = 126*r*(orbitUnits valid).index := by
  have e := VariableR301Correction.full_product
  rw [even] at e
  exact VariableOrbitSemiprime.integral (show 301=7*43 by decide) (by decide) (by decide)
    valid r evenFactor (by rw [show VariableOrbitFormula.count 301=602 by decide]; exact odd) e

theorem valuation : 43^2 ∣ classNumber (E 301) ∧ ¬43^3 ∣ classNumber (E 301) := by
  have eq := VariableOrbitValuation.transfer (by decide : Nat.Prime 43)
    (by decide +kernel : ¬43∣evenFactor) index identity
  rw [eq 2,eq 3]
  decide +kernel

#print axioms identity
#print axioms valuation

end
end Proofs.Beal.VariableR301ClassNumber
