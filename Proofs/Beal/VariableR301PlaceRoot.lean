module

public import Proofs.Beal.VariableR301PlaceBlocks
public import Proofs.Beal.VariableR301PlaceRootDigits
public import Proofs.Beal.VariableR301PlaceCyclotomic
import Mathlib.Tactic

/-! # A polynomial model for ξ at precision 84 -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceRoot
open VariableR301PlacePrime VariableR301PlaceData VariableR301PlaceUniformizer
open VariableSplitFiltrationTop VariableSplitFiltrationReduce VariableSplitFiltrationBlock
open VariableR301PlaceRootDigits (U first blocks)
open Polynomial
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
open scoped VariableR301GlobalField VariableOrbitUnits
local notation "E" => VariableOrbitUnits.E 301
local notation "O" => VariableOrbitUnits.O 301
local notation "gen" => VariableOrbitUnits.gen 301

theorem tangent : Near data (ev data U - (1+data.π)) 2 := by
  have e : head 2 U = 1+X := by
    simp [head,Finset.sum_range_succ,first.1,first.2]
  have q := congrArg (ev data) (VariableSplitFiltrationBlock.split 2 U)
  rw [e,map_add,map_add,map_one,map_mul,map_pow,ev_X] at q
  rw [q,add_sub_cancel_left]
  exact (data.power 2).byInt (ev_ok data _)

theorem root : Near data (ev data U-χ) 84 := by
  apply VariableR301PlaceCyclotomic.depth
  · have c : Near data (χ-1-data.π) 2 := by
      simpa only [Near,Nat.cast_ofNat] using
        (show 2 ≤ data.v (χ-1-data.π) from delta)
    rw [show ev data U-χ = (ev data U-(1+data.π))-(χ-1-data.π) by ring]
    exact tangent.sub c
  · simpa only [map_sub,map_pow,map_one] using VariableR301PlaceBlocks.test _ blocks

#print axioms root

end
end Proofs.Beal.VariableR301PlaceRoot
