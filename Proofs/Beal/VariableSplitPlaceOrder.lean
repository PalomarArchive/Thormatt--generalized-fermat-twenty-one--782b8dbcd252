module

public import Proofs.Beal.VariableSplitPlacePrime
import Mathlib.Tactic

/-! # Depth in the completion over 29 -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceOrder
open VariableR203OrbitUnits VariableSplitPlacePrime WithZero VariableR203Kernel
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

def depth (x : ℤᵐ⁰) : WithTop ℤ := if x=0 then ⊤ else ↑(-log x)

theorem depth_exp (a : ℤ) : depth (exp a) = ↑(-a) := by simp [depth]

theorem depth_le {x y : ℤᵐ⁰} : depth x ≤ depth y ↔ y ≤ x := by
  by_cases hx : x=0
  · subst x
    by_cases hy : y=0 <;> simp [depth,hy]
  by_cases hy : y=0
  · simp [depth,hy]
  simp only [depth,ite_eq_right hx,ite_eq_right hy,WithTop.coe_le_coe,neg_le_neg_iff,log_le_log hy hx]

def ord : AddValuation K (WithTop ℤ) :=
  AddValuation.of (fun x => depth (V x)) (by simp [depth]) (by simp [depth]) (by
    intro x y
    rw [min_le_iff,depth_le,depth_le,← le_max_iff]
    exact V.map_add x y) (by
    intro x y
    rw [map_mul]
    by_cases hx : V x=0
    · simp [depth,hx]
    by_cases hy : V y=0
    · simp [depth,hy]
    simp [depth,hx,hy,log_mul hx hy,add_comm])

theorem formula (x : K) : ord x = depth (V x) := rfl

theorem integral (x : K) : 0 ≤ ord x ↔ V x ≤ 1 := by
  rw [←ord.map_one,formula,formula,depth_le,map_one]

theorem small (x : K) : 1 ≤ ord x ↔ V x < 1 := by
  rw [formula]
  by_cases h : V x=0
  · simp [depth,h]
  rw [←exp_log h,depth_exp,exp_lt_one_iff,←WithTop.coe_one,WithTop.coe_le_coe]
  omega

theorem unit (x : K) : ord x = 0 ↔ V x = 1 := by
  rw [←ord.map_one,le_antisymm_iff,formula,formula,depth_le,depth_le,map_one]
  exact le_antisymm_iff.symm.trans eq_comm

theorem at_29 : ord 29 = 28 := by rw [formula,v_29,depth_exp]; norm_num

theorem small_incl (x : O) : 1 ≤ ord (incl x) ↔ red x = 0 := by rw [small,v_small]

theorem at_ξ : ord (χ - 1) = 1 := by
  have h : Associated ((hξ.toInteger-1)^28) (29:O) := by
    simpa only [Nat.cast_ofNat] using
      IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime 29 hξ
  have le {a b : O} (e : a ∣ b) : V (incl b) ≤ V (incl a) := by
    obtain ⟨c,rfl⟩ := e
    rw [map_mul,map_mul]
    exact mul_le_of_le_one_right zero_le (v_bound c)
  have e := le_antisymm (le h.symm.dvd) (le h.dvd)
  rw [map_pow,map_sub,map_one,show incl hξ.toInteger = χ from rfl,
    map_ofNat,map_pow,v_29] at e
  have eq : V (χ-1) = exp (-1:ℤ) := by
    apply (pow_left_inj₀ zero_le zero_le (by decide : (28:ℕ) ≠ 0)).mp
    rw [e,←exp_nsmul]
    norm_num
  rw [formula,eq,depth_exp]
  norm_num

#print axioms at_ξ
#print axioms at_29
#print axioms small

end
end Proofs.Beal.VariableSplitPlaceOrder
