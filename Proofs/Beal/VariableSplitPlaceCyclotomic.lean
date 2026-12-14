module

public import Proofs.Beal.VariableSplitPlaceData
import Mathlib.Tactic

/-! # Separation of the 29 roots with a fixed tangent -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceCyclotomic
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceOrder VariableSplitPlaceData VariableSplitPlaceUniformizer
open VariableSplitPlaceTame VariableSplitFiltrationTop Polynomial Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

theorem separation (i : ℕ) (hi : i < 28) : ord (χ - χ^(i+1)*χ) = 1 := by
  have hn : ((↑(i+1:ℕ)):F) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have h : Rep (∑ k ∈ range (i+1), χ^k) (i+1:ℕ) := by
    simpa using Rep.sum (s:=range (i+1)) rep_χ.pow
  rw [show χ - χ^(i+1)*χ = -((χ^(i+1)-1)*χ) by ring,
    ←geom_sum_mul,ord.map_neg,ord.map_mul,ord.map_mul,at_ξ,
    (unit _).mpr (h.unit hn),(unit _).mpr (rep_χ.unit one_ne_zero),zero_add,add_zero]

theorem product {x : K} (hx : 2 ≤ ord (x-χ)) (m : ℕ) (hm : m ≤ 28) :
    ord (∏ i ∈ range m, (x - χ^(i+1)*χ)) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : ord (χ - χ^(m+1)*χ) < ord (x-χ) := by
      rw [separation _ (by omega)]
      exact lt_of_lt_of_le (by norm_num) hx
    have e := ord.map_add_eq_of_lt_right h
    rw [sub_add_sub_cancel,separation _ (by omega)] at e
    rw [prod_range_succ,ord.map_mul,e,ih (by omega),Nat.cast_succ]

theorem depth {x : K} (near : Near data (x-χ) 2) (high : Near data (x^29-1) 84) :
    Near data (x-χ) 56 := by
  have poly := X_pow_sub_C_eq_prod prim (by decide) prim.pow_eq_one
  have e := congrArg (Polynomial.eval x) poly
  rw [eval_sub,eval_pow,eval_X,eval_C,eval_prod,show 29=28+1 by decide,prod_range_succ'] at e
  simp only [eval_sub,eval_X,eval_C,pow_zero,one_mul] at e
  have h : 2 ≤ ord (x-χ) := by simpa [Near,show data.v=ord from rfl] using near
  rw [Near,e,show data.v=ord from rfl,ord.map_mul,product h 28 le_rfl] at high
  change ((56:ℕ):WithTop ℤ) ≤ ord (x-χ)
  rw [show ((84:ℕ):WithTop ℤ) = ((28:ℕ):WithTop ℤ)+((56:ℕ):WithTop ℤ) by norm_num,
    WithTop.add_le_add_iff_left (by simp)] at high
  exact high

#print axioms depth

end
end Proofs.Beal.VariableSplitPlaceCyclotomic
