module

public import Proofs.Beal.VariableSplitPlaceIsometry
public import Proofs.Beal.VariableSplitUnitLocalData
public import Proofs.Beal.VariableSplitFiltrationCharacters
import Mathlib.Tactic

/-! # The deep local cutoff at conductor 203 from two explicit jet evaluations -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceLocal
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceOrder VariableSplitPlaceData VariableSplitPlaceIsometry
open VariableSplitUnitLocalData VariableSplitFiltrationTop VariableSplitFiltrationCoordinates
open VariableSplitFiltrationClosed VariableSplitFiltrationCharacters VariableSplitFiltrationLog
open VariableSplitFiltrationCancel VariableSplitSymbolCorrected VariableSplitSymbolTorsionLift
open Polynomial
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

local instance : CharZero K := charZero_of_injective_ringHom ι.injective

abbrev Ω := AlgebraicClosure K

theorem root : v Ω (algebraMap K Ω χ-1) = 1 := by
  rw [← map_one (algebraMap K Ω),←map_sub,VariableSplitPlaceIsometry.compat]
  change WithTop.map _ (ord (χ-1)) = _
  rw [at_ξ,←WithTop.coe_one,WithTop.map_coe]
  norm_num

theorem delta : 2 ≤ v Ω (algebraMap K Ω χ-1-algebraMap K Ω data.π) := by
  rw [← map_one (algebraMap K Ω),←map_sub,←map_sub,VariableSplitPlaceIsometry.compat]
  have h : 2 ≤ data.v (χ-1-data.π) := VariableSplitPlaceUniformizer.delta
  cases e : data.v (χ-1-data.π) with
  | top => rw [WithTop.map_top];exact le_top
  | coe k =>
    rw [e] at h
    rw [WithTop.map_coe]
    change ((2:ℤ):WithTop ℤ) ≤ ↑k at h
    change ((2:ℚ):WithTop ℚ) ≤ ↑(k:ℚ)
    rw [WithTop.coe_le_coe] at h ⊢
    exact_mod_cast h

theorem ram : data.π^(29-1)= -((29:ℕ):K) := VariableSplitPlaceUniformizer.ram

variable (h : Base ι)

def PrincipalLog : Prop :=
  ∀ (b : K) (U : (ZMod 29)[X]), UnitAt data b →
    VariableSplitFiltrationLift.reduce data b=image 29 U → U.coeff 0=1 →
    VariableSplitSymbolTorsionLift.red (h.L b)=(logarithm U).coeff 18

def AtDepth : Prop :=
  ∀ (i : ℕ), 0 < i → ∀ a : K, UnitAt data a →
    ∀ U : (ZMod 29)[X], U.coeff 0=1 →
      VariableSplitFiltrationLift.reduce data a=image 29 (C (data.r a)*U) →
    let x := data.π^(29+i)*a
    let Y := C (data.r a)*X^i*U
    h.L (1-x)=up (Y.coeff 17) ∧
      ∃ j : ZMod 29, h.D x=up j ∧ 2*j=twice_base (logarithm U) Y i 18

def localData (r : h.R=VariableSplitFiltrationFirst.R data) (pr : PrincipalLog h)
    {ρ : Ω → ZMod (29^2)} (lift : Lift h.R ρ) {g : Gal(Ω/K)} (act : h.Acts g) :
    Local data (h.inputs lift act) (v Ω) 18 where
  large := by decide
  lp := by decide
  lt := by decide
  res := VariableSplitFiltrationLift.residue ram (w:=(v Ω).comap (algebraMap K Ω))
    (VariableSplitPlaceIsometry.compat Ω)
  compat := VariableSplitPlaceIsometry.compat Ω
  iso := fun s x => fixed Ω s x
  ram := ram
  root := root
  delta := delta
  principal := by
    intro b U hb e he
    rw [VariableSplitPlaceIsometry.compat] at hb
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
    exact torsion ram (by decide) (VariableSplitPlaceIsometry.compat Ω) hx

theorem cutoff (p : h.P = data) (r : h.R=VariableSplitFiltrationFirst.R data)
    (pr : PrincipalLog h) (a : AtDepth h) : h.Small Ω := by
  intro ρ lift g act f model
  rw [p]
  let b := localData h r pr lift act
  intro x hx
  exact VariableSplitFiltrationClosed.cutoff b (jets b rfl r a) model hx

#print axioms localData
#print axioms cutoff

end
end Proofs.Beal.VariableSplitPlaceLocal
