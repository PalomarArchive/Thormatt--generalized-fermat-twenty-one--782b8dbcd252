module

public import Proofs.Beal.VariableAwaySlope
import Mathlib.Tactic

/-! # Three evaluations for the normalized slope modulo 841 -/

@[expose] public section
namespace Proofs.Beal.VariableSplitSevenSlope
open Polynomial
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

private abbrev R := ZMod (29^2)

/-- Evaluate the cross difference at a seventh root modulo 841. Since
29 is 1 modulo 7, taking a 29th power fixes this root. -/
private def cross (r t : R) : R :=
  ((1+t*r).val^29 : ℕ) * (t+r) - ((t+r).val^29 : ℕ) * (1+t*r)

private theorem necessary {t : R} (hd : cyclotomic 7 R ∣ VariableSlope.crossDifference 29 1 t)
    (r : R) (hr : ∑ i ∈ Finset.range 7, r^i = 0) (hf : r^29 = r) : cross r t = 0 := by
  have h : eval r (VariableSlope.crossDifference 29 1 t) = 0 := by
    obtain ⟨g,hg⟩ := hd
    rw [hg,eval_mul,cyclotomic_prime]
    simp only [eval_finsetSum,eval_pow,eval_X,hr,zero_mul]
  simp only [VariableSlope.crossDifference,eval_sub,eval_mul,eval_add,eval_pow,eval_C,
    eval_X,hf,one_mul] at h
  simpa only [cross,Nat.cast_pow,ZMod.natCast_zmod_val] using h

private abbrev valid (t : R) : Prop :=
  cross 190 t = 0 → cross 574 t = 0 → cross 605 t = 0 → t=0 ∨ t=1 ∨ 1+t=0

private theorem check : ∀ a b : Fin 29, valid ((a.val*29+b.val : ℕ) : R) := by
  intro a
  fin_cases a <;> decide +kernel

theorem slope : VariableAwaySlope.Sound 7 29 := by
  refine VariableAwaySlope.sound (p:=7) (q:=29) ?_ (by decide)
  intro t hd _
  have h := check ⟨t.val/29,by have : t.val < 841 := t.val_lt; omega⟩ ⟨t.val%29,by omega⟩
  change valid ((t.val/29*29+t.val%29 : ℕ) : R) at h
  rw [Nat.div_add_mod',ZMod.natCast_zmod_val] at h
  exact h (necessary hd 190 (by decide +kernel) (by decide))
    (necessary hd 574 (by decide +kernel) (by decide))
    (necessary hd 605 (by decide +kernel) (by decide))

theorem scalar : VariableSlope.ScalarTests 7 29 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms slope
#print axioms scalar

end
end Proofs.Beal.VariableSplitSevenSlope
