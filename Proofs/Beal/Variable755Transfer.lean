module

public import Proofs.Beal.Variable755Power
public import Proofs.Beal.Variable755Units
import Mathlib.Tactic

/-! # The order-25 extension at conductor 755

The smaller class group may have 5-torsion. Assume only that the image
of the ratio homomorphism has order prime to five.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Transfer
open NumberField Variable755Field VariableAwayFields
open Variable755Power (ratio)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

theorem no_inverted (classes : Nat.Coprime 5 (Nat.card (ratio K E J).range)) :
    VariableDetection.NoInvertedClasses 5 J := by
  have hz := z_primitive E h
  have hξ := xi_primitive E h
  have power : hz.toInteger ^ 151 = 1 := Subtype.ext hz.pow_eq_one
  have inverse : hz.toInteger ^ 150 * hz.toInteger = 1 := by rw [←pow_succ]; exact power
  refine Variable755Power.no_inverted (k:=2) τ gen J τ_comm
    (VariableConductorGenerator.j_sq E h) power inverse ?_ (by decide : Odd 5)
    period hξ (j_xi E h hξ.pow_eq_one) Variable755Units.unitNorms classes
  intro ρ eq
  exact sep ρ (congrArg (fun a : 𝓞 E => (a:E)) eq)

#print axioms no_inverted
end
end Proofs.Beal.Variable755Transfer
