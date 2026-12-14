module

public import Proofs.Beal.VariableOrbitCorrection
public import Proofs.Beal.VariableR301Orbit
import Mathlib.Tactic

/-! # Corrected orbit logarithms at conductor 301 -/

@[expose] public section
namespace Proofs.Beal.VariableR301Correction
open Finset DirichletCharacter Polynomial VariableOrbitDistribution VariableOrbitParity
open VariableOrbitZeta (Character)
open VariableR301Orbit (F)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

def extra := VariableOrbitCorrection.extra (N:=301) 7 43 1 2 5 29

theorem extra_eq (χ : Character 301) :
    extra χ =
    if χ.conductor=7 then
      1-χ.primitiveCharacter (43:ZMod χ.conductor)+42*(χ.primitiveCharacter (5:ZMod χ.conductor)-1)
    else if χ.conductor=43 then
      1-χ.primitiveCharacter (7:ZMod χ.conductor)+12*(χ.primitiveCharacter (29:ZMod χ.conductor)-1)
    else 1 := by
  norm_num [extra,VariableOrbitCorrection.extra]

private theorem eval (z : ℂ) :
    aeval z F = (1-z)*geom 3 (z^7)^2*geom 3 (z^43)^1 := by
  rw [VariableR301Orbit.eval_F]
  have eq (t : ℂ) : geom 3 t = 1+t+t^2 := by simp [geom,sum_range_succ]
  rw [eq,eq,pow_one,←pow_mul,←pow_mul]

theorem full_eq (χ : Character 301) (hn : χ ≠ 1) :
    correctedLog F χ = extra χ * primitiveLog χ :=
  VariableOrbitCorrection.full_eq (by decide : 301=7*43) (by decide) (by decide) (by decide)
    (by decide : ((3:ℕ):ZMod 7)*(5:ℕ)=1) (by decide : ((3:ℕ):ZMod 43)*(29:ℕ)=1) eval χ hn

theorem full_product :
    (∏ χ ∈ evenChars 301, ‖correctedLog F χ‖) =
      (∏ χ ∈ evenChars 301, ‖extra χ‖) * ∏ χ ∈ evenChars 301, ‖primitiveLog χ‖ :=
  VariableOrbitCorrection.full_product (by decide : 301=7*43) (by decide) (by decide) (by decide)
    (by decide : ((3:ℕ):ZMod 7)*(5:ℕ)=1) (by decide : ((3:ℕ):ZMod 43)*(29:ℕ)=1) eval

#print axioms extra_eq
#print axioms full_eq
#print axioms full_product

end
end Proofs.Beal.VariableR301Correction
