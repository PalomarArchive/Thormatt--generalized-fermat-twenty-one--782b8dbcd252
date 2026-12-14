module

public import Proofs.Beal.VariableR301PlaceData
public import Proofs.Beal.VariableSplitFiltrationReduce
import Mathlib.Tactic

/-! # The integer 1208 models the chosen seventh root at precision 84 -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceSeven
open VariableR301PlacePrime VariableR301PlaceData VariableR301PlaceOrder VariableR301PlaceUniformizer
open VariableR301PlaceTame VariableSplitFiltrationTop VariableSplitFiltrationReduce Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
open scoped VariableR301GlobalField VariableOrbitUnits
local notation "E" => VariableOrbitUnits.E 301
local notation "O" => VariableOrbitUnits.O 301
local notation "gen" => VariableOrbitUnits.gen 301

theorem seven : Rep w 4 := by
  rw [←red_z]
  exact Rep.of_O VariableR301Admissible.hz.toInteger

theorem represents : Rep (1208:K) 4 := by
  have h : Rep ((1208:ℕ):K) ((1208:ℕ):F) :=
    ⟨(integral _).mp (VariableSplitFiltrationPower.nat_int data 1208),res_nat data 1208⟩
  rw [show ((1208:ℕ):F) = 4 by decide] at h
  exact h

theorem diff : Near data (w - 1208) 84 := by
  have s := Rep.sum (s:=range 7) (fun i => (seven.pow i).mul (represents.pow (7-1-i)))
  have nz : (∑ i ∈ range 7, (4:F)^i * (4:F)^(7-1-i)) ≠ 0 := by decide +kernel
  suffices g : Near data (w^7-1208^7) 84 by
    rw [Near,←geom_sum₂_mul,show data.v=ord from rfl,ord.map_mul,(unit _).mpr (s.unit nz),
      zero_add] at g
    exact g
  have h : w^7 = 1 := by
    rw [w,←map_pow,VariableR301Admissible.hz.pow_eq_one,map_one]
  obtain ⟨b,hb⟩ : (43:ℤ)^2 ∣ 1-(1208:ℤ)^7 := by decide
  have e : (1:K)-1208^7 = 43^2*(b:K) := by
    simpa only [Int.cast_sub,Int.cast_one,Int.cast_pow,Int.cast_mul,Int.cast_ofNat] using
      congrArg (Int.cast (R:=K)) hb
  have t : (43:K)^2 = data.π^84 := by
    rw [show 84=42*2 by decide,pow_mul,show data.π^42 = -43 from ram,neg_sq]
  rw [h,e,t]
  exact (data.power 84).byInt (int_ok data b)

theorem inv : Near data (w⁻¹ - (1208:K)^6) 84 := by
  have h : w^7 = 1 := by
    rw [w,←map_pow,VariableR301Admissible.hz.pow_eq_one,map_one]
  have e : w⁻¹ = w^6 := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ,h]
  rw [e,←geom_sum₂_mul,mul_comm]
  exact diff.byInt ((integral _).mpr
    (Rep.sum (s:=range 6) (fun i => (seven.pow i).mul (represents.pow (6-1-i)))).int)

#print axioms diff
#print axioms inv

end
end Proofs.Beal.VariableR301PlaceSeven
