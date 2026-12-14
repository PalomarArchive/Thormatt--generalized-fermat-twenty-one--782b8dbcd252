module

public import Proofs.Beal.Variable755Power
public import Proofs.Beal.Variable1379Units
import Mathlib.Tactic

/-! # The order-49 extension at conductor 1379

The smaller class group may have 7-torsion. Assume only that the image
of the ratio homomorphism has order prime to seven.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Transfer
open NumberField Variable1379Field VariableAwayFields
open Variable755Power (ratio)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

theorem no_inverted (classes : Nat.Coprime 7 (Nat.card (ratio K E J).range)) :
    VariableDetection.NoInvertedClasses 7 J := by
  have hz := z_primitive E h
  have hξ := xi_primitive E h
  have power : hz.toInteger ^ 197 = 1 := Subtype.ext hz.pow_eq_one
  have inverse : hz.toInteger ^ 196 * hz.toInteger = 1 := by rw [←pow_succ]; exact power
  refine Variable755Power.no_inverted (k:=2) τ gen J τ_comm
    (VariableConductorGenerator.j_sq E h) power inverse ?_ (by decide : Odd 7)
    period hξ (j_xi E h hξ.pow_eq_one) Variable1379Units.unitNorms classes
  intro ρ eq
  exact sep ρ (congrArg (fun a : 𝓞 E => (a:E)) eq)

#print axioms no_inverted
end
end Proofs.Beal.Variable1379Transfer
