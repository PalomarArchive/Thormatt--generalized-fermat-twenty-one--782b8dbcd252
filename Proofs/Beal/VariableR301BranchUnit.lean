module

public import Proofs.Beal.VariableR301CubicTransfer
public import Proofs.Beal.VariableR301UnitAction
public import Proofs.Beal.VariableR203Principal
import Mathlib.Tactic

/-! # The three signed branch generators and their common target -/

@[expose] public section
namespace Proofs.Beal.VariableR301BranchUnit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitUnits VariableCusp VariableR301Admissible
open VariableR301UnitAction (two two_z)
open VariableCover VariableLocalization
open VariableExclusion (powerClass)
open VariableR301CubicBranch (target)
local notation "K" => E 301
open scoped VariableR301GlobalField

def H (i : ℕ) (hi : ¬7∣i) : Kˣ :=
  Units.mk0 (1-z^i) (sub_ne_zero.mpr (fun e => hi ((hz.pow_eq_one_iff_dvd i).mp e.symm)))

theorem disc_eq : (1-z)^2 = -z*disc := by
  have h : z ≠ 0 := hz.ne_zero (by decide)
  rw [disc,neg_mul,mul_sub,mul_add,mul_inv_cancel₀ h]
  ring

theorem scale_ne (br : Branch) : 2 * br.scale 7 43 disc ≠ 0 := by
  have h2 : (2:K) ≠ 0 := by norm_num
  have h7 : ((7:ℕ):K) ≠ 0 := by norm_num
  apply mul_ne_zero h2
  cases br with
  | axis => exact div_ne_zero (pow_ne_zero _ disc_ne) h2
  | unramified => exact div_ne_zero (pow_ne_zero _ h7) h2
  | ramified => exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h7)

def constant (br : Branch) : Kˣ := Units.mk0 (((2 * br.scale 7 43 disc)⁻¹)^2)
  (pow_ne_zero 2 (inv_ne_zero (scale_ne br)))

abbrev h1 := H 1 (by decide)
abbrev h2 := H 2 (by decide)
abbrev h4 := H 4 (by decide)

theorem ratio : (↑(h1/h2) : K) = (1+z)⁻¹ := by
  rw [Units.val_div_eq_div_val]
  change (1-z^1)/(1-z^2) = (1+z)⁻¹
  rw [pow_one,show 1-z^2=(1-z)*(1+z) by ring,div_mul_eq_div_div,div_self minus_ne,one_div]

theorem axis_class : powerClass 43 (η .axis) = powerClass 43 ((h1/h2)^2) := by
  apply VariableR203Principal.eq_class.mpr
  refine ⟨-z/disc,?_⟩
  rw [Units.val_pow_eq_pow_val,ratio]
  change ((2 * (disc^22/2 * ((1+z)/(1-z))))⁻¹)^2 = _
  rw [←mul_assoc,mul_div_cancel₀ _ (by norm_num : (2:K) ≠ 0),mul_inv,inv_div,
    mul_pow,div_pow,disc_eq,←inv_pow,←pow_mul,div_pow,
    show (-z)^43 = -z by
      rw [show 43=2*21+1 by rfl,pow_succ,pow_mul,neg_sq,←pow_mul,
        show 2*21=7*6 by rfl,pow_mul,hz.pow_eq_one,one_pow,one_mul]]
  have h : (disc^(22*2))⁻¹ * disc = (disc^43)⁻¹ := by
    rw [show 22*2=43+1 by rfl,pow_succ disc 43,mul_inv,mul_assoc,inv_mul_cancel₀ disc_ne,mul_one]
  rw [div_eq_mul_inv,div_eq_mul_inv,←h]
  simp only [inv_pow]
  ring

theorem infinity_class (br : Branch) :
    η br = (h1^2/h2)^2 * constant br := by
  have e : h1^2/h2 = h1 * (h1/h2) := by rw [sq,mul_div_assoc]
  apply Units.ext
  rw [e,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_mul,ratio]
  change ((2*(br.scale 7 43 disc * ((1+z)/(1-z))))⁻¹)^2 =
    ((1-z^1)*(1+z)⁻¹)^2 * ((2*br.scale 7 43 disc)⁻¹)^2
  rw [←mul_assoc,mul_inv,inv_div,div_eq_mul_inv,pow_one,mul_pow,mul_comm]

theorem constant_fixed {br : Branch} (h : br ≠ .axis) :
    two (constant br:K) = (constant br:K) := by
  change two (((2 * br.scale 7 43 disc)⁻¹)^2) = _
  change _ = ((2 * br.scale 7 43 disc)⁻¹)^2
  cases br with
  | axis => exact (h rfl).elim
  | unramified | ramified =>
    simp only [Branch.scale,map_pow,map_inv₀,map_mul,map_ofNat,map_div₀,map_natCast]


def D : Kˣ := h1*h2^36*h4^6

theorem D_eq : (D:K) = (1-z)*(1-z^2)^36*(1-z^4)^6 := by
  rw [D,Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
  simp [h1,h2,h4,H]

theorem cycle :
    two (h1:K) = (h2:K) ∧ two (h2:K) = (h4:K) ∧ two (h4:K) = (h1:K) := by
  change two (1-z^1)=1-z^2 ∧ two (1-z^2)=1-z^4 ∧ two (1-z^4)=1-z^1
  simp only [map_sub,map_one,map_pow,two_z,←pow_mul]
  rw [show 2*4=7+1 by rfl,pow_succ z 7,hz.pow_eq_one,one_mul,pow_one]
  exact ⟨trivial,trivial,rfl⟩

#print axioms D_eq
#print axioms cycle
#print axioms axis_class
#print axioms infinity_class
#print axioms constant_fixed

end
end Proofs.Beal.VariableR301BranchUnit
