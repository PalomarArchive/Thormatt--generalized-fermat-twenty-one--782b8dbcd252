module

public import Proofs.Beal.VariableR301PlaceTame
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

/-! # A uniformizer with exact 42nd power equal to minus 43 -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceUniformizer
open VariableR301PlacePrime VariableR301PlaceOrder VariableR301PlaceTame
open VariableR301Admissible Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
open scoped VariableR301GlobalField VariableOrbitUnits
local notation "E" => VariableOrbitUnits.E 301
local notation "O" => VariableOrbitUnits.O 301
local notation "gen" => VariableOrbitUnits.gen 301

theorem prim : IsPrimitiveRoot χ 43 := hξ.map_of_injective ι.injective

theorem rep_χ : Rep χ 1 := by
  rw [←red_ξ]
  exact Rep.of_O hξ.toInteger

def B : K := ∏ i ∈ range 42, ∑ k ∈ range (i+1), χ^k

theorem factor : (χ - 1)^42 * B = 43 := by
  have e := IsPrimitiveRoot.prod_pow_sub_one_eq_order (n:=42) prim
  have eq : ∏ _i ∈ range 42, (χ-1) = (χ-1)^42 := by rw [prod_const,card_range]
  rw [B,←eq,←prod_mul_distrib]
  simp only [mul_geom_sum]
  norm_num [χ] at e ⊢
  exact e

theorem principal : Rep (-B) 1 := by
  have u (i : ℕ) : Rep (∑ k ∈ range (i+1), χ^k) ((↑(i+1:ℕ)):F) := by
    simpa using Rep.sum (s:=range (i+1)) rep_χ.pow
  have v := (Rep.prod (s:=range 42) u).neg
  rw [←Nat.cast_prod,prod_range_add_one_eq_factorial,
    show -((Nat.factorial 42:ℕ):F)=1 by decide] at v
  exact v

def t : K := (root principal).exists.choose
theorem t_rep : Rep t 1 := (root principal).exists.choose_spec.1
theorem t_pow : t^42 = -B := (root principal).exists.choose_spec.2

def π : K := (χ-1)*t

theorem uniform : ord π = 1 := by
  rw [π,ord.map_mul,at_ξ,(unit _).mpr (t_rep.unit one_ne_zero),add_zero]

theorem ram : π^42 = -43 := by
  rw [π,mul_pow,t_pow,mul_neg,factor]

theorem delta : 2 ≤ ord (χ-1-π) := by
  have e : 1 ≤ ord (1-t) := (small _).mpr (Rep.one.close t_rep)
  rw [π,←mul_one_sub,ord.map_mul,at_ξ]
  exact (show (2:WithTop ℤ)=1+1 by norm_num).trans_le (add_le_add le_rfl e)

#print axioms uniform
#print axioms ram
#print axioms delta

end
end Proofs.Beal.VariableR301PlaceUniformizer
