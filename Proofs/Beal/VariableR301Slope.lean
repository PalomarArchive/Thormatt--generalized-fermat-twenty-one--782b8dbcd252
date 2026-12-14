module

public import Proofs.Beal.VariableAwaySlope
import Mathlib.Tactic

/-! # Three evaluations of the normalized slope modulo 1849 -/

@[expose] public section
namespace Proofs.Beal.VariableR301Slope
open Polynomial
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

private abbrev R := ZMod (43^2)

/-- The seventh roots modulo 1849 are fixed by the 43rd power.
The natural-number powers keep the reductions short in the finite test. -/
private def cross (r t : R) : R :=
  ((1+t*r).val^43 : ℕ) * (t+r) - ((t+r).val^43 : ℕ) * (1+t*r)

private theorem necessary {t : R} (hd : cyclotomic 7 R ∣ VariableSlope.crossDifference 43 1 t)
    (r : R) (hr : ∑ i ∈ Finset.range 7, r^i = 0) (hf : r^43 = r) : cross r t = 0 := by
  have h : eval r (VariableSlope.crossDifference 43 1 t) = 0 := by
    obtain ⟨g,hg⟩ := hd
    rw [hg,eval_mul,cyclotomic_prime]
    simp only [eval_finsetSum,eval_pow,eval_X,hr,zero_mul]
  simp only [VariableSlope.crossDifference,eval_sub,eval_mul,eval_add,eval_pow,eval_C,
    eval_X,hf,one_mul] at h
  simpa only [cross,Nat.cast_pow,ZMod.natCast_zmod_val] using h

private abbrev valid (t : R) : Prop :=
  cross 78 t = 0 → cross 537 t = 0 → cross 1208 t = 0 → t=0 ∨ t=1 ∨ 1+t=0

private theorem check : ∀ a b : Fin 43, valid ((a.val*43+b.val : ℕ) : R) := by
  intro a
  fin_cases a <;> decide +kernel

theorem slope : VariableAwaySlope.Sound 7 43 := by
  refine VariableAwaySlope.sound (p:=7) (q:=43) ?_ (by decide)
  intro t hd _
  have h := check ⟨t.val/43,by have : t.val < 1849 := t.val_lt; omega⟩ ⟨t.val%43,by omega⟩
  change valid ((t.val/43*43+t.val%43 : ℕ) : R) at h
  rw [Nat.div_add_mod',ZMod.natCast_zmod_val] at h
  exact h (necessary hd 78 (by decide +kernel) (by decide))
    (necessary hd 537 (by decide +kernel) (by decide))
    (necessary hd 1208 (by decide +kernel) (by decide))

theorem scalar : VariableSlope.ScalarTests 7 43 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms slope
#print axioms scalar

end
end Proofs.Beal.VariableR301Slope
