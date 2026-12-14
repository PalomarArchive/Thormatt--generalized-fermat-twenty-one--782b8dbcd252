module

public import Proofs.Beal.VariableSplitPlaceTame
import Mathlib.Tactic

/-! # Canonical multiplicative section of reduction at 29 -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceTeich
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceTame VariableSplitPlaceOrder
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

variable {x y : K} {a b : F}

theorem quot (h : Rep x a) (g : Rep y a) (ha : a ≠ 0) : Rep (x/y) 1 := by
  simpa only [div_eq_mul_inv,mul_inv_cancel₀ ha] using h.mul (g.inv ha)

theorem uniq (h : Rep x a) (g : Rep y a) (ha : a ≠ 0) (u : x^28=1) (v : y^28=1) :
    x = y := by
  have e := (quot h g ha).unique Rep.one (by rw [div_pow,u,v,one_pow,div_one])
  exact (div_eq_one_iff_eq (g.ne ha)).mp e

theorem exists_rep (ha : a ≠ 0) : ∃ x : K, Rep x a ∧ x^28=1 := by
  have rep : Rep (a.val:K) a := by
    simpa only [map_natCast,ZMod.natCast_zmod_val] using Rep.of_O a.val
  have u : Rep ((a.val:K)^28) 1 := by
    simpa only [show a^28=1 from ZMod.pow_card_sub_one_eq_one ha] using rep.pow 28
  obtain ⟨t,⟨ht,e⟩,_⟩ := root u
  refine ⟨a.val*t⁻¹, ?_,?_⟩
  · simpa using rep.mul (ht.inv one_ne_zero)
  · rw [mul_pow,inv_pow,e,mul_inv_cancel₀ (u.ne one_ne_zero)]

def teich (a : F) : K := if ha : a ≠ 0 then (exists_rep ha).choose else 0

theorem lifts (ha : a ≠ 0) : Rep (teich a) a := by
  rw [teich,dite_eq_left ha]
  exact (exists_rep ha).choose_spec.1

theorem pow (ha : a ≠ 0) : teich a ^ 28 = 1 := by
  rw [teich,dite_eq_left ha]
  exact (exists_rep ha).choose_spec.2

theorem eq (h : Rep x a) (ha : a ≠ 0) (e : x^28 = 1) : x = teich a :=
  uniq h (lifts ha) ha e (pow ha)

theorem one : teich 1 = 1 := (eq Rep.one one_ne_zero (one_pow 28)).symm

theorem mul (ha : a ≠ 0) (hb : b ≠ 0) : teich (a*b) = teich a * teich b := by
  exact (eq ((lifts ha).mul (lifts hb)) (mul_ne_zero ha hb)
    (by rw [mul_pow,pow ha,pow hb,mul_one])).symm

theorem seventh : w = teich 7 := by
  have rep : Rep w 7 := by
    rw [←red_z]
    exact Rep.of_O VariableR203Kernel.hz.toInteger
  apply eq rep (by decide)
  change ι _ ^ (7*4) = 1
  rw [pow_mul,←map_pow,VariableR203Kernel.hz.pow_eq_one,map_one,one_pow]

#print axioms seventh
#print axioms mul

end
end Proofs.Beal.VariableSplitPlaceTeich
