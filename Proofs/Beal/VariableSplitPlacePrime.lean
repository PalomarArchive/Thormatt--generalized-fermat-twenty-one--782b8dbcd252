module

public import Proofs.Beal.VariableR203LocalLine
public import Proofs.Beal.VariableR203LocalMap
public import Proofs.Beal.VariableR203Ramification
public import Proofs.Beal.VariableSplitUnitAction
import Mathlib.Tactic

/-! # A prime of conductor 203 with seventh root reducing to seven -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlacePrime
open VariableR203OrbitUnits VariableR203LocalMap VariableR203Kernel VariableSplitUnitAction
open IsDedekindDomain NumberField WithZero
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

def point : B →+* F :=
  AdjoinRoot.lift (RingHom.id F) 1 (by simp [cyclo])

def red : O →+* F := point.comp (reduce 1 (by decide)).toRingHom

theorem red_gen : red gen = 7 := by
  change point (reduce 1 _ gen) = _
  rw [reduce_gen,pow_one,map_mul,map_ofNat,show point T = 1 from AdjoinRoot.lift_root ..,mul_one,map_ofNat]

theorem red_z : red hz.toInteger = 7 := by
  have e : hz.toInteger = gen^29 := RingOfIntegers.coe_injective (by
    rw [map_pow]; rfl)
  rw [e,map_pow,red_gen]
  decide

theorem red_ξ : red hξ.toInteger = 1 := by
  have e : hξ.toInteger = gen^7 := RingOfIntegers.coe_injective (by
    rw [map_pow]; rfl)
  rw [e,map_pow,red_gen]
  decide

theorem ker_29 : (29:O) ∈ RingHom.ker red := by
  rw [RingHom.mem_ker,map_ofNat]
  decide

def place : HeightOneSpectrum O := ⟨RingHom.ker red, RingHom.ker_isPrime _, fun h =>
  (by norm_num : (29:O) ≠ 0) (Ideal.mem_bot.mp (h ▸ ker_29))⟩

theorem above : (29:O) ∈ place.asIdeal := ker_29

abbrev K := place.adicCompletion E
def ι : E →+* K := algebraMap E K
def incl : O →+* K := ι.comp (algebraMap O E)
abbrev χ : K := ι ξ
abbrev w : K := ι z
abbrev V : Valuation K ℤᵐ⁰ := Valued.v

theorem v_field (x : E) : V (ι x) = place.valuation E x :=
  VariableR203LocalLine.compatible place x

theorem v_incl (x : O) : V (incl x) = place.intValuation x := by
  rw [incl,RingHom.comp_apply,v_field,place.valuation_of_algebraMap]

theorem v_bound (x : O) : V (incl x) ≤ 1 := (v_incl x).trans_le (place.intValuation_le_one x)

theorem v_small (x : O) : V (incl x) < 1 ↔ red x = 0 := by
  rw [v_incl,place.intValuation_lt_one_iff_mem]
  exact RingHom.mem_ker

theorem v_29 : V 29 = WithZero.exp (-28:ℤ) := by
  rw [← show incl 29 = 29 from map_ofNat _ _,v_incl,VariableR203Ramification.value place above]

theorem radical : ∃ t : K, incl (VariableR203Kernel.t:O) = t^29 :=
  VariableR203LocalLine.root place above hz hξ

#print axioms red_z
#print axioms red_ξ
#print axioms v_29
#print axioms radical

end
end Proofs.Beal.VariableSplitPlacePrime
