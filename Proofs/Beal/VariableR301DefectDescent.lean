module

public import Proofs.Beal.VariableR301DefectBlocked
public import Proofs.Beal.VariableR301DepthDescent
import Mathlib.Tactic

/-! # Integer exclusion from the two weighted tests at the prime over four -/

@[expose] public section
namespace Proofs.Beal.VariableR301DefectDescent
open VariableR301DefectAway (Detection)
open VariableR301Centered (Good seven nine)
open scoped VariableR301GlobalField
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

theorem excluded (detect : ∀ m, Good m → Detection m)
    {a b c : ℤ} (nonzero : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1)
    (eq : a^7+b^7=c^43) : False := by
  refine VariableR301DepthDescent.excluded ?_ nonzero prim eq
  intro M _ _ _ i _ br m hs
  have hm : Good m := by
    simpa only [Good,Finset.mem_insert,Finset.mem_singleton] using hs
  exact VariableR301DefectBlocked.blocked M hm br i (detect m hm)

theorem integer_excluded (d₇ : Detection 7) (d₉ : Detection 9)
    {a b c : ℤ} (nonzero : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1)
    (eq : a^7+b^7=c^43) : False := by
  refine excluded ?_ nonzero prim eq
  rintro m (rfl|rfl)
  · exact d₇
  · exact d₉

#print axioms excluded
#print axioms integer_excluded

end
end Proofs.Beal.VariableR301DefectDescent
