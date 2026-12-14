module

public import Proofs.Beal.VariableSplitPlaceLocal
public import Proofs.Beal.VariableSplitPlaceParity
public import Proofs.Beal.VariableSplitPlaceScale
public import Proofs.Beal.VariableSplitSymbolJetCorrected
public import Proofs.Beal.VariableSplitFiltrationLParity
import Mathlib.Tactic

/-! # Actual weight-19 primitive and weight-18 character -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceBase
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceData VariableSplitPlaceLocal VariableSplitPlaceParity
open VariableSplitUnitLocalData VariableSplitSymbolJetBound VariableSplitFiltrationFirst
open VariableSplitFiltrationTop
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

theorem main : Window 29 28 19 75 := ⟨by decide,rfl,by decide,by decide,rfl⟩
theorem low : Window 29 28 18 74 := ⟨by decide,rfl,by decide,by decide,rfl⟩

def h : Base ι where
  P := data
  w := weight
  tame := tame
  weight := rfl
  ext := compatible
  R := R data
  add := character ram (by decide)
  normal := normal ram (by decide)
    (by simpa only [Near,Nat.cast_ofNat] using
       (show 2 ≤ data.v (χ-1-data.π) from VariableSplitPlaceUniformizer.delta))
  L := VariableSplitFiltrationLCharacter.L data low
  linear := VariableSplitFiltrationLCharacter.character low ram
  D := VariableSplitSymbolJetFirst.D data main
  first := fun hx hy => VariableSplitSymbolJetFirst.first main ram low hx hy
  raw := VariableSplitSymbolJetCorrected.raw data main ram

theorem principal : PrincipalLog h :=
  fun _ _ hx e u => VariableSplitFiltrationLPrincipal.principal low ram hx e u

theorem kill : h.L χ = 0 :=
  VariableSplitFiltrationLParity.kill low ram (by decide) chi_unit
    inv inv_π inv_χ (fun x h => by rw [inv_ord]; exact h)

theorem scales {x : K} (hx : UnitAt data x) :
    h.L (weight.σ x) = (2^29:ZMod (29^2))^18 * h.L x := by
  have e : ∀ x, 0 ≤ data.v x → 0 ≤ data.v (VariableSplitPlaceAction.σ x) := by
    intro x hx
    exact (VariableSplitPlaceOrder.integral _).mpr
      ((VariableSplitPlaceAction.isometry x).trans_le ((VariableSplitPlaceOrder.integral _).mp hx))
  change VariableSplitFiltrationLCharacter.L data low (VariableSplitPlaceAction.σ x) =
    (2^29:ZMod (29^2))^18 * VariableSplitFiltrationLCharacter.L data low x
  simpa only [Int.cast_pow,Int.cast_ofNat] using
    VariableSplitFiltrationLParity.scale low ram hx VariableSplitPlaceAction.σ
      (2^29) (by decide) VariableSplitPlaceScale.scale e

#print axioms h
#print axioms principal
#print axioms kill
#print axioms scales

end
end Proofs.Beal.VariableSplitPlaceBase
