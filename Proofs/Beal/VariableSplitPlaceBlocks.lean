module

public import Proofs.Beal.VariableSplitPlaceData
public import Proofs.Beal.VariableSplitFiltrationBlock
import Mathlib.Tactic

/-! # Testing a local polynomial through three ramification blocks -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceBlocks
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceData VariableSplitPlaceUniformizer
open VariableSplitFiltrationTop VariableSplitFiltrationReduce VariableSplitFiltrationBlock
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

def block (F : ℤ[X]) := F - C (29:ℤ) * tail 28 F + C ((29:ℤ)^2) * tail 56 F

theorem folded (F : ℤ[X]) : ev data F =
    ev data (head 28 (block F)) + data.π^84 * ev data (tail 84 F) := by
  have iter (a b : ℕ) : tail a (tail b F) = tail (a+b) F := by
    ext i
    rw [coeff_tail,coeff_tail,coeff_tail,add_assoc]
  have sum : head 28 (block F) =
      head 28 F - C (29:ℤ) * head 28 (tail 28 F) + C ((29:ℤ)^2) * head 28 (tail 56 F) := by
    ext i
    simp only [coeff_head,coeff_add,coeff_sub,coeff_C_mul,block]
    split <;> simp
  have e (G : ℤ[X]) : ev data G = ev data (head 28 G) - 29 * ev data (tail 28 G) := by
    have z := congrArg (ev data) (VariableSplitFiltrationBlock.split 28 G)
    rw [map_add,map_mul,map_pow,ev_X,show data.π^28 = -29 from ram,neg_mul,←sub_eq_add_neg] at z
    exact z
  rw [sum,map_add,map_sub,map_mul,map_mul,ev_C,ev_C,e F,e (tail 28 F),
    iter 28 28,show 28+28 = (56:ℕ) by decide,e (tail 56 F),iter 28 56,
    show 28+56 = (84:ℕ) by decide,show 84=28*3 by decide,pow_mul,
    show data.π^28 = -29 from ram]
  norm_num
  ring

theorem test (F : ℤ[X]) (h : ∀ i < 28, (29:ℤ)^3 ∣ F.coeff i -
    29*F.coeff (i+28) + 29^2*F.coeff (i+56)) : Near data (ev data F) 84 := by
  rw [folded]
  apply data.v.map_le_add _ ((data.power 84).byInt (ev_ok data _))
  rw [head,map_sum]
  apply data.v.map_le_sum
  intro i hi
  have e : (29:ℤ)^3 ∣ (block F).coeff i := by
    rw [block,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_tail,coeff_tail]
    exact h i (mem_range.mp hi)
  obtain ⟨b,hb⟩ := e
  rw [map_mul,map_pow,ev_X,ev_C,hb,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  have t : (29:K)^3 = -data.π^84 := by
    rw [show 84=28*3 by decide,pow_mul,show data.π^28 = -29 from ram]
    ring
  rw [t,neg_mul,neg_mul,data.v.map_neg]
  exact ((data.power 84).byInt (int_ok data b)).byInt (data.power i).int

#print axioms test

end
end Proofs.Beal.VariableSplitPlaceBlocks
