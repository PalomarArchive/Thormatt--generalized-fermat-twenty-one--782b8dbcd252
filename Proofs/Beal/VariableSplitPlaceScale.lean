module

public import Proofs.Beal.VariableSplitPlaceData
public import Proofs.Beal.VariableSplitFiltrationReduce
import Mathlib.Tactic

/-! # Integer approximation to the action on the uniformizer -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceScale
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceData VariableSplitPlaceAction
open VariableSplitPlaceOrder VariableSplitPlaceUniformizer VariableSplitPlaceTeich
open VariableSplitFiltrationTop VariableSplitFiltrationReduce VariableSplitPlaceTame Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

def k : ℤ := 2^29

theorem digit : Rep (k:K) 2 := by
  refine ⟨(integral _).mp (int_ok data k),?_⟩
  exact (res_int data k).trans (by decide : (k:F) = 2)

theorem prec : (56:WithTop ℤ) ≤ ord (1-(k:K)^28) := by
  obtain ⟨b,h⟩ : (29:ℤ)^2 ∣ 1-k^28 := by decide
  have eq : 1-(k:K)^28 = (29:K)^2*(b:K) := by
    simpa only [Int.cast_sub,Int.cast_one,Int.cast_pow,Int.cast_mul,Int.cast_ofNat] using
      congrArg (Int.cast (R:=K)) h
  rw [eq,ord.map_mul,ord.map_pow,at_29]
  have e : (56:WithTop ℤ) = 2 • (28:WithTop ℤ) := by rw [two_smul]; norm_num
  exact e.trans_le (le_add_of_nonneg_right (int_ok data b))

theorem approx : (56:WithTop ℤ) ≤ ord (teich 2 - (k:K)) := by
  have n : (2:F) ≠ 0 := by decide
  have g := Rep.sum (s:=range 28)
    (fun i => ((lifts n).pow i).mul (digit.pow (28-1-i)))
  have e : (∑ i ∈ range 28, (2:F)^i * (2:F)^(28-1-i)) = 14 := by
    calc
      _ = ∑ _i ∈ range 28, (2:F)^27 := by
        apply sum_congr rfl
        intro i hi
        rw [←pow_add,show i+(28-1-i)=27 by have := mem_range.mp hi; omega]
      _ = 14 := by rw [sum_const,card_range,nsmul_eq_mul]; decide
  rw [e] at g
  have h := prec
  rw [←VariableSplitPlaceTeich.pow n,←geom_sum₂_mul,ord.map_mul,
    (unit _).mpr (g.unit (by decide)),zero_add] at h
  exact h

theorem scale : Near data (σ data.π - ((2^29:ℤ):K)*data.π) (2*28) := by
  change ((2*28:ℕ):WithTop ℤ) ≤ ord (σ π-(k:K)*π)
  rw [eig,mul_comm π,←sub_mul,ord.map_mul,uniform]
  exact (show ((2*28:ℕ):WithTop ℤ) ≤ 56 by norm_num).trans
    (le_add_of_le_of_nonneg approx zero_le_one)

#print axioms scale

end
end Proofs.Beal.VariableSplitPlaceScale
