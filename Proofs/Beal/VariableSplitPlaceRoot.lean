module

public import Proofs.Beal.VariableSplitPlaceBlocks
public import Proofs.Beal.VariableSplitPlaceRootDigits
public import Proofs.Beal.VariableSplitPlaceCyclotomic
import Mathlib.Tactic

/-! # A polynomial model for ξ at precision 56 -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceRoot
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceData VariableSplitPlaceUniformizer
open VariableSplitFiltrationTop VariableSplitFiltrationReduce VariableSplitFiltrationBlock
open VariableSplitPlaceRootDigits (U first blocks)
open Polynomial
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

theorem tangent : Near data (ev data U - (1+data.π)) 2 := by
  have e : head 2 U = 1+X := by
    simp [head,Finset.sum_range_succ,first.1,first.2]
  have q := congrArg (ev data) (VariableSplitFiltrationBlock.split 2 U)
  rw [e,map_add,map_add,map_one,map_mul,map_pow,ev_X] at q
  rw [q,add_sub_cancel_left]
  exact (data.power 2).byInt (ev_ok data _)

theorem root : Near data (ev data U-χ) 56 := by
  apply VariableSplitPlaceCyclotomic.depth
  · have c : Near data (χ-1-data.π) 2 := by
      simpa only [Near,Nat.cast_ofNat] using
        (show 2 ≤ data.v (χ-1-data.π) from delta)
    rw [show ev data U-χ = (ev data U-(1+data.π))-(χ-1-data.π) by ring]
    exact tangent.sub c
  · simpa only [map_sub,map_pow,map_one] using VariableSplitPlaceBlocks.test _ blocks

#print axioms root

end
end Proofs.Beal.VariableSplitPlaceRoot
