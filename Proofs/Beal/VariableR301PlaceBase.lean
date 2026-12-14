module

public import Proofs.Beal.VariableR301PlaceLocal
public import Proofs.Beal.VariableR301PlaceParity
public import Proofs.Beal.VariableR301PlaceScale
public import Proofs.Beal.VariableR301PlaceWindow
public import Proofs.Beal.VariableSplitSymbolJetCorrected
public import Proofs.Beal.VariableSplitFiltrationLParity
import Mathlib.Tactic

/-! # The weight-m primitive and weight-(m−1) character at conductor 301 -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceBase
open VariableR301PlacePrime VariableR301PlaceData VariableR301PlaceLocal VariableR301PlaceParity
open VariableR301PlaceWindow (main low)
open VariableR301LocalData VariableSplitSymbolJetBound VariableSplitFiltrationFirst
open VariableSplitFiltrationTop
open scoped VariableR301GlobalField
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable (m : ℕ) (hm : m=7 ∨ m=9)

theorem odd (hm : m=7 ∨ m=9) : Odd m := by rcases hm with rfl|rfl <;> decide

def h : Base m ι where
  P := data
  w := weight m (odd m hm)
  tame := tame m (odd m hm) (by rcases hm with rfl|rfl <;> decide)
  weight := rfl
  ext := fun x => by
    rw [VariableR301UnitAction.b_s]
    exact compatible m (odd m hm) x
  R := R data
  add := character ram (by decide)
  normal := normal ram (by decide)
    (by simpa only [Near,Nat.cast_ofNat] using
       (show 2 ≤ data.v (χ-1-data.π) from VariableR301PlaceUniformizer.delta))
  L := VariableSplitFiltrationLCharacter.L data (low m hm)
  linear := VariableSplitFiltrationLCharacter.character (low m hm) ram
  D := VariableSplitSymbolJetFirst.D data (main m hm)
  first := fun hx hy => VariableSplitSymbolJetFirst.first (main m hm) ram (low m hm) hx hy
  raw := VariableSplitSymbolJetCorrected.raw data (main m hm) ram

theorem principal : PrincipalLog (h m hm) :=
  fun _ _ hx e u => VariableSplitFiltrationLPrincipal.principal (low m hm) ram hx e u

theorem kill : (h m hm).L χ = 0 :=
  VariableSplitFiltrationLParity.kill (low m hm) ram
    (by rcases hm with rfl|rfl <;> decide) chi_unit
    inv inv_π inv_χ (fun x h => by rw [inv_ord]; exact h)

theorem preserves (x : K) (hx : 0 ≤ data.v x) : 0 ≤ data.v (VariableR301PlaceAction.σ x) :=
  (VariableR301PlaceOrder.integral _).mpr
    ((VariableR301PlaceAction.isometry x).trans_le ((VariableR301PlaceOrder.integral _).mp hx))

theorem scales {x : K} (hx : UnitAt data x) :
    (h m hm).L (VariableR301PlaceAction.σ x) =
      (3^43:ZMod (43^2))^(m-1) * (h m hm).L x := by
  change VariableSplitFiltrationLCharacter.L data (low m hm) (VariableR301PlaceAction.σ x) =
    (3^43:ZMod (43^2))^(m-1) * VariableSplitFiltrationLCharacter.L data (low m hm) x
  simpa only [Int.cast_pow,Int.cast_ofNat] using
    VariableSplitFiltrationLParity.scale (low m hm) ram hx VariableR301PlaceAction.σ
      (3^43) (by decide) VariableR301PlaceScale.scale preserves

#print axioms h
#print axioms principal
#print axioms kill
#print axioms scales

end
end Proofs.Beal.VariableR301PlaceBase
