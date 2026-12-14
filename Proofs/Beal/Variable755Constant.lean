module

public import Proofs.Beal.Variable755Words
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Tactic

/-! # The constant circular-unit word at conductor 151

The missing exponent 1 contributes δ. Pairing each nonzero residue
with its negative in the cyclotomic product gives
δ^75 times the product of the 74 circular units equal to 151.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Constant
open NumberField VariableRealFactor VariableUnits Variable755KernelData
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 600000

scoped instance : Fact (Nat.Prime 151) := ⟨by decide⟩

variable {K : Type*} [Field K] {z : K} (hz : IsPrimitiveRoot z 151)

private def pair (z : K) (n : ℕ) := (1-z^n)*(1-(z^n)⁻¹)

include hz in
private theorem pairs : (∏ i : Fin 75, pair z (i.val+1)) = 151 := by
  have h := IsPrimitiveRoot.prod_one_sub_pow_eq_order (n:=150) hz
  rw [←Fin.prod_univ_eq_prod_range] at h
  norm_num only [Nat.cast_ofNat, show (150:K)+1 = 151 by norm_num] at h
  rw [←h]
  unfold pair
  rw [Finset.prod_mul_distrib,Fin.prod_univ_add (a:=75) (b:=75)]
  refine congrArg₂ (· * ·) rfl ?_
  apply Fintype.prod_equiv Fin.revPerm
  intro i
  have e : (z^(i.val+1))⁻¹ = z^((Fin.natAdd 75 (Fin.revPerm i)).val+1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [←pow_add]
    have num : ∀ j : Fin 75, j.val+1+((Fin.natAdd 75 (Fin.revPerm j)).val+1) = 151 :=
      by decide +kernel
    rw [num,hz.pow_eq_one]
  rw [e]

variable [NumberField K] [IsCMField K]

def allUnits : (O K)ˣ := ∏ i : J 151, circular hz i

include hz

private theorem pair_delta {n : ℕ} (h : IsPrimitiveRoot (z^n) 151) :
    algebraMap (O K) K (delta h) = pair z n := by
  have nz := hz.ne_zero (by decide)
  rw [map_delta,pair]
  field_simp
  ring

theorem product : delta hz ^ 75 * (allUnits hz:O K) = 151 := by
  have size : Fintype.card (J 151) = 74 := Fintype.card_fin _
  have first : algebraMap (O K) K (delta hz) = pair z 1 := by
    rw [map_delta,pair,pow_one]
    have nz := hz.ne_zero (by decide)
    field_simp
    ring
  have mid : delta hz ^ 75 * (allUnits hz:O K) =
      delta hz * ∏ i : J 151, delta hz * (circular hz i:O K) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      size, allUnits, Units.coe_prod]
    rw [←mul_assoc,←pow_succ']
  apply FaithfulSMul.algebraMap_injective (O K) K
  have h := pairs hz
  rw [Fin.prod_univ_succ] at h
  rw [mid,map_mul,map_prod,map_ofNat,first,←h]
  refine congrArg₂ (· * ·) rfl ?_
  apply Finset.prod_congr rfl
  intro i _
  rw [circular_spec]
  exact pair_delta hz _

omit [IsCMField K] in
theorem constant_word (k : ZMod 5) :
    unitWord hz (comb k 0 0 0) = allUnits hz ^ k.val := by
  simp [unitWord,comb,allUnits,Finset.prod_pow]

theorem clear (k : ZMod 5) :
    ∃ r < 5, ∃ v : O K, (151:O K)^(2*r)*(unitWord hz (comb k 0 0 0):O K) = v^5 := by
  have choices : ∀ j : ZMod 5, ∃ r : Fin 5, 5 ∣ 2*r.val+j.val := by decide +kernel
  obtain ⟨r,m,hm⟩ := choices k
  refine ⟨r.val,r.isLt,delta hz ^ (30*r.val)*(allUnits hz:O K)^m,?_⟩
  rw [constant_word,Units.val_pow_eq_pow_val,←product hz,mul_pow, mul_assoc,
    ←pow_add,hm,mul_pow,←pow_mul,←pow_mul,←pow_mul]
  rw [show 75*(2*r.val)=30*r.val*5 by ring,Nat.mul_comm 5 m]

#print axioms product
#print axioms clear

end
end Proofs.Beal.Variable755Constant
