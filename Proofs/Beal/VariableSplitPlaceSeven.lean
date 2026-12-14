module

public import Proofs.Beal.VariableSplitPlaceData
public import Proofs.Beal.VariableSplitFiltrationReduce
import Mathlib.Tactic

/-! # The integer 645 models the chosen seventh root at precision 56 -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceSeven
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceData VariableSplitPlaceOrder VariableSplitPlaceUniformizer
open VariableSplitPlaceTame VariableSplitFiltrationTop VariableSplitFiltrationReduce Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

theorem seven : Rep w 7 := by
  rw [←red_z]
  exact Rep.of_O VariableR203Kernel.hz.toInteger

theorem represents : Rep (645:K) 7 := by
  have h : Rep ((645:ℕ):K) ((645:ℕ):F) :=
    ⟨(integral _).mp (VariableSplitFiltrationPower.nat_int data 645),res_nat data 645⟩
  rw [show ((645:ℕ):F) = 7 by decide] at h
  exact h

theorem diff : Near data (w - 645) 56 := by
  have s := Rep.sum (s:=range 7) (fun i => (seven.pow i).mul (represents.pow (7-1-i)))
  have nz : (∑ i ∈ range 7, (7:F)^i * (7:F)^(7-1-i)) ≠ 0 := by decide +kernel
  suffices g : Near data (w^7-645^7) 56 by
    rw [Near,←geom_sum₂_mul,show data.v=ord from rfl,ord.map_mul,(unit _).mpr (s.unit nz),
      zero_add] at g
    exact g
  have h : w^7 = 1 := by
    rw [w,←map_pow,VariableR203Kernel.hz.pow_eq_one,map_one]
  obtain ⟨b,hb⟩ : (29:ℤ)^2 ∣ 1-(645:ℤ)^7 := by decide
  have e : (1:K)-645^7 = 29^2*(b:K) := by
    simpa only [Int.cast_sub,Int.cast_one,Int.cast_pow,Int.cast_mul,Int.cast_ofNat] using
      congrArg (Int.cast (R:=K)) hb
  have t : (29:K)^2 = data.π^56 := by
    rw [show 56=28*2 by decide,pow_mul,show data.π^28 = -29 from ram,neg_sq]
  rw [h,e,t]
  exact (data.power 56).byInt (int_ok data b)

theorem inv : Near data (w⁻¹ - (645:K)^6) 56 := by
  have h : w^7 = 1 := by
    rw [w,←map_pow,VariableR203Kernel.hz.pow_eq_one,map_one]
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
end Proofs.Beal.VariableSplitPlaceSeven
