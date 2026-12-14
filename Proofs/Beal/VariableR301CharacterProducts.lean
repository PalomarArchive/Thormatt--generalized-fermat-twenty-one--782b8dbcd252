module

public import Proofs.Beal.VariableR301Coordinates
public import Proofs.Beal.VariableR301Correction
import Mathlib.Tactic

/-! # Odd and corrected even products over all Dirichlet characters of conductor dividing 301 -/

@[expose] public section
namespace Proofs.Beal.VariableR301CharacterProducts
open Finset VariableOrbitParity VariableR301Coordinates
open VariableR301Products (r num level evenFactor)
open VariableOrbitRectangle (bernoulli corrected)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

private theorem bernoulli_eq (i j : ℕ) :
    bernoulli table root i j = num root i j / (level i j:ℂ) := by
  have e : VariableOrbitCoordinates.exponent table i j = VariableR301Products.exponent i j :=
    funext (exponent_eq i j)
  rw [bernoulli,e]
  rfl

private theorem corrected_eq (i j : ℕ) :
    corrected table root 1 2 5 29 i j = VariableR301Products.extra root i j := by
  rw [corrected,VariableR301Products.extra]
  simp only [exponent_eq,show VariableOrbitCoordinates.level 7 43 i j=level i j from rfl]
  norm_num

/-- Absolute primitive Bernoulli product with its exact normalization. -/
theorem odd : (∏ χ ∈ oddChars 301, ‖primitiveBernoulli χ‖) = (r:ℝ)*2^126/602 := by
  rw [VariableOrbitRectangle.odd table root_order]
  simp_rw [bernoulli_eq]
  exact VariableR301Products.odd root root_order

/-- Geometric correction on the nontrivial even characters, including
both proper conductors with their respective multiplicities. -/
theorem even : (∏ χ ∈ evenChars 301, ‖VariableR301Correction.extra χ‖) = (evenFactor:ℝ) := by
  rw [VariableR301Correction.extra,VariableOrbitRectangle.even table root_order 1 2
    (by decide : Nat.Coprime 5 7) (by decide : Nat.Coprime 29 43)]
  simp_rw [corrected_eq]
  exact VariableR301Products.even root root_order

#print axioms odd
#print axioms even

end
end Proofs.Beal.VariableR301CharacterProducts
