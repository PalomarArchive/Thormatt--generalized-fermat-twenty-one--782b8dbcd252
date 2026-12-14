module

public import Proofs.Beal.VariableR301PlaceData
public import Proofs.Beal.VariableSplitFiltrationBlock
import Mathlib.Tactic

/-! # Testing a local polynomial through three ramification blocks -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceBlocks
open VariableR301PlacePrime VariableR301PlaceData VariableR301PlaceUniformizer
open VariableSplitFiltrationTop VariableSplitFiltrationReduce VariableSplitFiltrationBlock
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
open scoped VariableR301GlobalField VariableOrbitUnits
local notation "E" => VariableOrbitUnits.E 301
local notation "O" => VariableOrbitUnits.O 301
local notation "gen" => VariableOrbitUnits.gen 301

def block (F : ℤ[X]) := F - C (43:ℤ) * tail 42 F + C ((43:ℤ)^2) * tail 84 F

theorem folded (F : ℤ[X]) : ev data F =
    ev data (head 42 (block F)) + data.π^126 * ev data (tail 126 F) := by
  have iter (a b : ℕ) : tail a (tail b F) = tail (a+b) F := by
    ext i
    rw [coeff_tail,coeff_tail,coeff_tail,add_assoc]
  have sum : head 42 (block F) =
      head 42 F - C (43:ℤ) * head 42 (tail 42 F) + C ((43:ℤ)^2) * head 42 (tail 84 F) := by
    ext i
    simp only [coeff_head,coeff_add,coeff_sub,coeff_C_mul,block]
    split <;> simp
  have e (G : ℤ[X]) : ev data G = ev data (head 42 G) - 43 * ev data (tail 42 G) := by
    have z := congrArg (ev data) (VariableSplitFiltrationBlock.split 42 G)
    rw [map_add,map_mul,map_pow,ev_X,show data.π^42 = -43 from ram,neg_mul,←sub_eq_add_neg] at z
    exact z
  rw [sum,map_add,map_sub,map_mul,map_mul,ev_C,ev_C,e F,e (tail 42 F),
    iter 42 42,show 42+42 = (84:ℕ) by decide,e (tail 84 F),iter 42 84,
    show 42+84 = (126:ℕ) by decide,show 126=42*3 by decide,pow_mul,
    show data.π^42 = -43 from ram]
  norm_num
  ring

theorem test (F : ℤ[X]) (h : ∀ i < 42, (43:ℤ)^3 ∣ F.coeff i -
    43*F.coeff (i+42) + 43^2*F.coeff (i+84)) : Near data (ev data F) 126 := by
  rw [folded]
  apply data.v.map_le_add _ ((data.power 126).byInt (ev_ok data _))
  rw [head,map_sum]
  apply data.v.map_le_sum
  intro i hi
  have e : (43:ℤ)^3 ∣ (block F).coeff i := by
    rw [block,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_tail,coeff_tail]
    exact h i (mem_range.mp hi)
  obtain ⟨b,hb⟩ := e
  rw [map_mul,map_pow,ev_X,ev_C,hb,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  have t : (43:K)^3 = -data.π^126 := by
    rw [show 126=42*3 by decide,pow_mul,show data.π^42 = -43 from ram]
    ring
  rw [t,neg_mul,neg_mul,data.v.map_neg]
  exact ((data.power 126).byInt (int_ok data b)).byInt (data.power i).int

#print axioms test

end
end Proofs.Beal.VariableR301PlaceBlocks
