module

public import Proofs.Beal.VariableR301PlaceData
public import Proofs.Beal.VariableSplitFiltrationReduce
import Mathlib.Tactic

/-! # Integer approximation to the action on the uniformizer -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceScale
open VariableR301PlacePrime VariableR301PlaceData VariableR301PlaceAction
open VariableR301PlaceOrder VariableR301PlaceUniformizer VariableR301PlaceTeich
open VariableSplitFiltrationTop VariableSplitFiltrationReduce VariableR301PlaceTame Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
open scoped VariableR301GlobalField VariableOrbitUnits
local notation "E" => VariableOrbitUnits.E 301
local notation "O" => VariableOrbitUnits.O 301
local notation "gen" => VariableOrbitUnits.gen 301

def k : ℤ := 3^43

theorem digit : Rep (k:K) 3 := by
  refine ⟨(integral _).mp (int_ok data k),?_⟩
  exact (res_int data k).trans (by decide : (k:F) = 3)

theorem prec : (84:WithTop ℤ) ≤ ord (1-(k:K)^42) := by
  obtain ⟨b,h⟩ : (43:ℤ)^2 ∣ 1-k^42 := by decide
  have eq : 1-(k:K)^42 = (43:K)^2*(b:K) := by
    simpa only [Int.cast_sub,Int.cast_one,Int.cast_pow,Int.cast_mul,Int.cast_ofNat] using
      congrArg (Int.cast (R:=K)) h
  rw [eq,ord.map_mul,ord.map_pow,at_43]
  have e : (84:WithTop ℤ) = 2 • (42:WithTop ℤ) := by rw [two_smul]; norm_num
  exact e.trans_le (le_add_of_nonneg_right (int_ok data b))

theorem approx : (84:WithTop ℤ) ≤ ord (teich 3 - (k:K)) := by
  have n : (3:F) ≠ 0 := by decide
  have g := Rep.sum (s:=range 42)
    (fun i => ((lifts n).pow i).mul (digit.pow (42-1-i)))
  have e : (∑ i ∈ range 42, (3:F)^i * (3:F)^(42-1-i)) = 14 := by
    calc
      _ = ∑ _i ∈ range 42, (3:F)^41 := by
        apply sum_congr rfl
        intro i hi
        rw [←pow_add,show i+(42-1-i)=41 by have := mem_range.mp hi; omega]
      _ = 14 := by rw [sum_const,card_range,nsmul_eq_mul]; decide
  rw [e] at g
  have h := prec
  rw [←VariableR301PlaceTeich.pow n,←geom_sum₂_mul,ord.map_mul,
    (unit _).mpr (g.unit (by decide)),zero_add] at h
  exact h

theorem scale : Near data (σ data.π - ((3^43:ℤ):K)*data.π) (2*42) := by
  change ((2*42:ℕ):WithTop ℤ) ≤ ord (σ π-(k:K)*π)
  rw [eig,mul_comm π,←sub_mul,ord.map_mul,uniform]
  exact (show ((2*42:ℕ):WithTop ℤ) ≤ 84 by norm_num).trans
    (le_add_of_le_of_nonneg approx zero_le_one)

#print axioms scale

end
end Proofs.Beal.VariableR301PlaceScale
