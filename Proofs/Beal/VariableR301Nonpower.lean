module

public import Proofs.Beal.VariableR301Centered
import Mathlib.Tactic

/-! # The two centered units are nonpowers at a single split prime -/

@[expose] public section
namespace Proofs.Beal.VariableR301Nonpower
open VariableR301Centered VariableOrbitUnits VariableR301Orbit VariableOrbitLocalKernel
open VariableDetection (asUnit)
open VariableExclusion (powerClass)
open VariableCover (powers)
noncomputable section
set_option maxRecDepth 9500
set_option maxHeartbeats 1500000
private instance : Fact (Nat.Prime 12041) := ⟨by norm_num⟩

theorem residue_seven : word 7 (13^43:P) (13^7:P) = 9486 ∧ (9486:P)^280 ≠ 1 := by
  decide +kernel

theorem residue_nine : word 9 (13^43:P) (13^7:P) = 9543 ∧ (9543:P)^280 ≠ 1 := by
  decide +kernel

private theorem lift {N q : ℕ} [NeZero N] [NeZero q] {u : U N}
    (eq : cls q N u = 1) : ∃ w : U N, u = w^q := by
  change powerClass q (asUnit (E N) u) = 1 at eq
  obtain ⟨y,hy⟩ := (QuotientGroup.eq_one_iff _).mp eq
  change y^q = asUnit (E N) u at hy
  have h : (y:E N)^q = ((u : O N) : E N) := congrArg Units.val hy
  have hi : IsIntegral ℤ (y:E N) := IsIntegral.of_pow (NeZero.pos q) (h ▸ (u:O N).property)
  let v : O N := ⟨y,hi⟩
  have hv : v^q = (u:O N) := Subtype.ext h
  have unit : IsUnit v := (isUnit_pow_iff (NeZero.ne q)).mp (hv ▸ u.isUnit)
  exact ⟨unit.unit,Units.ext (by rw [Units.val_pow_eq_pow_val,IsUnit.unit_spec,hv])⟩

theorem nontrivial {m : ℕ} (hm : Good m) : T m ≠ 1 := by
  intro h
  obtain ⟨v,hv⟩ := lift ((word_class m).trans h)
  let f := reduceUnit prim (by decide) 1
  have e : (f (product_unit (weight m)).unit : P)^280 = 1 := by
    rw [hv,map_pow,Units.val_pow_eq_pow_val,←pow_mul]
    exact ZMod.pow_card_sub_one_eq_one (f v).ne_zero
  let φ := specialize prim (by decide) 1
  have root : φ (gen 301) = 13 := by
    rw [show φ = specialize prim (by decide) 1 from rfl,specialize_gen]
    rfl
  change (φ.toRingHom (word m z w))^280 = 1 at e
  have u : φ.toRingHom (gen 301) = 13 := root
  rw [map_word,z,w,map_pow,map_pow,u] at e
  rcases hm with rfl|rfl
  · rw [residue_seven.1] at e
    exact residue_seven.2 e
  · rw [residue_nine.1] at e
    exact residue_nine.2 e

#print axioms nontrivial
end
end Proofs.Beal.VariableR301Nonpower
