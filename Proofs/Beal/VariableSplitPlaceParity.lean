module

public import Proofs.Beal.VariableSplitPlaceData
import Mathlib.Tactic

/-! # Inversion on roots and sign on the uniformizer -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceParity
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceTame VariableSplitPlaceOrder
open VariableSplitPlaceTeich VariableSplitPlaceUniformizer VariableSplitPlaceAction
open VariableSplitPlaceData VariableSplitFiltrationTop VariableSplitComplement
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

def inv : K ≃+* K := σ^14

theorem chi_unit : UnitAt data χ := (unit _).mpr (rep_χ.unit one_ne_zero)

theorem inv_χ : inv χ = χ⁻¹ := by
  have e : σ χ = χ^2 := by
    rw [χ,action,delta_twentynine E VariableR203Kernel.hξ.pow_eq_one,map_pow]
  have f (n : ℕ) : (σ^n) χ = χ^(2^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ σ]
      change (σ^n) (σ χ) = _
      rw [e,map_pow,ih,←pow_mul,pow_succ]
  rw [inv,f]
  apply eq_inv_of_mul_eq_one_left
  rw [←pow_succ]
  rw [show 2^14+1=29*565 by decide,pow_mul,prim.pow_eq_one,one_pow]

theorem inv_π : inv data.π = -data.π := by
  have f (n : ℕ) : (σ^n) π = π * teich ((2:F)^n) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,VariableSplitPlaceTeich.one,mul_one]; rfl
    | succ n ih =>
      rw [pow_succ' σ]
      change σ ((σ^n) π) = _
      have nz := pow_ne_zero n (by decide : (2:F) ≠ 0)
      have t : σ (teich ((2:F)^n)) = teich ((2:F)^n) := weight.fixes nz
      rw [ih,map_mul,eig,t,mul_assoc,←VariableSplitPlaceTeich.mul (by decide) nz,pow_succ']
  have u : (-1:K) = teich (-1) :=
    VariableSplitPlaceTeich.eq Rep.one.neg (by decide) (by norm_num)
  change (σ^14) π = -π
  rw [f,show (2:F)^14 = -1 by decide,←u,mul_neg_one]

theorem inv_ord (x : K) : data.v (inv x) = data.v x := by
  have f (n : ℕ) : ord ((σ^n) x) = ord x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' σ]
      change ord (σ ((σ^n) x)) = _
      rw [formula,isometry,←formula,ih]
  exact f 14

#print axioms inv_χ
#print axioms inv_π
#print axioms inv_ord

end
end Proofs.Beal.VariableSplitPlaceParity
