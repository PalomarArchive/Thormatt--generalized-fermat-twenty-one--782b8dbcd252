module

public import Proofs.Beal.VariableR301PlaceIsometry
public import Proofs.Beal.VariableR301LocalData
public import Proofs.Beal.VariableSplitFiltrationCharacters
import Mathlib.Tactic

/-! # The deep local cutoff at conductor 301 via the prime over four -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceLocal
open VariableR301PlacePrime VariableR301PlaceOrder VariableR301PlaceData VariableR301PlaceIsometry
open VariableR301LocalData VariableSplitFiltrationTop VariableSplitFiltrationCoordinates
open VariableSplitFiltrationClosed VariableSplitFiltrationCharacters VariableSplitFiltrationLog
open VariableSplitFiltrationCancel VariableSplitSymbolCorrected VariableSplitSymbolTorsionLift
open Polynomial
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
open scoped VariableR301GlobalField VariableOrbitUnits
local notation "E" => VariableOrbitUnits.E 301
local notation "O" => VariableOrbitUnits.O 301
local notation "gen" => VariableOrbitUnits.gen 301

local instance : CharZero K := charZero_of_injective_ringHom ι.injective

abbrev Ω := AlgebraicClosure K

theorem root : v Ω (algebraMap K Ω χ-1) = 1 := by
  rw [← map_one (algebraMap K Ω),←map_sub,VariableR301PlaceIsometry.compat]
  change WithTop.map _ (ord (χ-1)) = _
  rw [at_ξ,←WithTop.coe_one,WithTop.map_coe]
  norm_num

theorem delta : 2 ≤ v Ω (algebraMap K Ω χ-1-algebraMap K Ω data.π) := by
  rw [← map_one (algebraMap K Ω),←map_sub,←map_sub,VariableR301PlaceIsometry.compat]
  have h : 2 ≤ data.v (χ-1-data.π) := VariableR301PlaceUniformizer.delta
  cases e : data.v (χ-1-data.π) with
  | top => rw [WithTop.map_top];exact le_top
  | coe k =>
    rw [e] at h
    rw [WithTop.map_coe]
    change ((2:ℤ):WithTop ℤ) ≤ ↑k at h
    change ((2:ℚ):WithTop ℚ) ≤ ↑(k:ℚ)
    rw [WithTop.coe_le_coe] at h ⊢
    exact_mod_cast h

theorem ram : data.π^(43-1)= -((43:ℕ):K) := VariableR301PlaceUniformizer.ram

variable {m : ℕ} (h : Base m ι)

def PrincipalLog : Prop :=
  ∀ (b : K) (U : (ZMod 43)[X]), UnitAt data b →
    VariableSplitFiltrationLift.reduce data b=image 43 U → U.coeff 0=1 →
    VariableSplitSymbolTorsionLift.red (h.L b)=(logarithm U).coeff (m-1)

def localData (hm : m=7 ∨ m=9) (r : h.R=VariableSplitFiltrationFirst.R data) (pr : PrincipalLog h)
    {ρ : Ω → ZMod (43^2)} (lift : Lift h.R ρ) {g : Gal(Ω/K)} (act : h.Acts g) :
    Local data (h.inputs lift act) (v Ω) (m-1) where
  large := by decide
  lp := by omega
  lt := by omega
  res := VariableSplitFiltrationLift.residue ram (w:=(v Ω).comap (algebraMap K Ω))
    (VariableR301PlaceIsometry.compat Ω)
  compat := VariableR301PlaceIsometry.compat Ω
  iso := fun s x => fixed Ω s x
  ram := ram
  root := root
  delta := delta
  principal := by
    intro b U hb e he
    rw [VariableR301PlaceIsometry.compat] at hb
    have u : UnitAt data b := by
      unfold UnitAt
      cases t : data.v b with
      | top => rw [t,WithTop.map_top] at hb; simp at hb
      | coe k =>
        rw [t,WithTop.map_coe] at hb
        exact_mod_cast hb
    exact pr b U u e he
  torsion := by
    intro x hx
    change h.R x = 0
    rw [r]
    exact torsion ram (by decide) (VariableR301PlaceIsometry.compat Ω) hx

#print axioms localData
end
end Proofs.Beal.VariableR301PlaceLocal
