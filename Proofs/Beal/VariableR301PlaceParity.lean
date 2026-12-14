module

public import Proofs.Beal.VariableR301PlaceData
import Mathlib.Tactic

/-! # Inversion on roots and sign on the uniformizer -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceParity
open VariableR301PlacePrime VariableR301PlaceTame VariableR301PlaceOrder
open VariableR301PlaceTeich VariableR301PlaceUniformizer VariableR301PlaceAction
open VariableR301PlaceData VariableSplitFiltrationTop
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
open scoped VariableR301GlobalField VariableOrbitUnits
local notation "E" => VariableOrbitUnits.E 301
local notation "O" => VariableOrbitUnits.O 301
local notation "gen" => VariableOrbitUnits.gen 301

def inv : K ≃+* K := σ^21

theorem chi_unit : UnitAt data χ := (unit _).mpr (rep_χ.unit one_ne_zero)

theorem inv_χ : inv χ = χ⁻¹ := by
  have e : σ χ = χ^3 := by
    rw [χ,action]
    exact (congrArg ι VariableR301GlobalField.tame_ξ).trans (map_pow _ _ _)
  have f (n : ℕ) : (σ^n) χ = χ^(3^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ σ]
      change (σ^n) (σ χ) = _
      rw [e,map_pow,ih,←pow_mul,pow_succ]
  rw [inv,f]
  apply eq_inv_of_mul_eq_one_left
  rw [←pow_succ]
  rw [show 3^21+1=43*243264028 by decide,pow_mul,prim.pow_eq_one,one_pow]

theorem inv_π : inv data.π = -data.π := by
  have f (n : ℕ) : (σ^n) π = π * teich ((3:F)^n) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,VariableR301PlaceTeich.one,mul_one]; rfl
    | succ n ih =>
      rw [pow_succ' σ]
      change σ ((σ^n) π) = _
      have nz := pow_ne_zero n (by decide : (3:F) ≠ 0)
      have t : σ (teich ((3:F)^n)) = teich ((3:F)^n) := (weight 7 (by decide)).fixes nz
      rw [ih,map_mul,eig,t,mul_assoc,←VariableR301PlaceTeich.mul (by decide) nz,pow_succ']
  have u : (-1:K) = teich (-1) :=
    VariableR301PlaceTeich.eq Rep.one.neg (by decide) (by norm_num)
  change (σ^21) π = -π
  rw [f,show (3:F)^21 = -1 by decide,←u,mul_neg_one]

theorem inv_ord (x : K) : data.v (inv x) = data.v x := by
  have f (n : ℕ) : ord ((σ^n) x) = ord x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' σ]
      change ord (σ ((σ^n) x)) = _
      rw [formula,isometry,←formula,ih]
  exact f 21

#print axioms inv_χ
#print axioms inv_π
#print axioms inv_ord

end
end Proofs.Beal.VariableR301PlaceParity
