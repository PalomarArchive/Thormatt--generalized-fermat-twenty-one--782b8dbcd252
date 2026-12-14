module

public import Proofs.Beal.VariableSplitPlaceMonomialLog
import Mathlib.Tactic

/-! # Scaled logarithms of the two quotients in each signed row -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceRowLog
open VariableR203OrbitUnits VariableSplitPlaceAtoms VariableSplitPlaceTable VariableSplitPlaceTableMain
open VariableSplitPlaceEvalLift VariableSplitSymbolJets PowerSeries
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

variable {f g : S} {s t : T}

theorem sum (u : Reads f s) (v : Reads g t) :
    Reads (f+g) (fun n => s n+t n) := by
  intro n hn
  have h := (u n hn).add (v n hn)
  split_ifs at * <;> simpa only [map_add,mul_add] using h

theorem diff (u : Reads f s) (v : Reads g t) :
    Reads (f+ -g) (fun n => s n-t n) := by
  intro n hn
  have h := (u n hn).sub (v n hn)
  split_ifs at * <;> simpa only [map_add,map_neg,mul_add,mul_neg,sub_eq_add_neg] using h

theorem left (i j m : ℕ) (hi : ¬7∣i) (hm : m+1<29) :
    Reads ((minus i hi).entry / (plus (i+j) (m+1)).entry).f
      (lift (VariableSplitPlaceEvalRows.left i j m)) := by
  intro n hn
  rw [lift,cast_left]
  exact diff (VariableSplitPlaceMonomialLog.neg i hi)
    (VariableSplitPlaceMonomialLog.pos (i+j) (m+1) hm) n hn

theorem right (i j m : ℕ) (hm : m+1<29) :
    Reads ((VariableSplitPlaceAtoms.monomial i 1).entry * (plus j m).entry / (plus (i+j) (m+1)).entry).f
      (lift (VariableSplitPlaceEvalRows.right i j m)) := by
  intro n hn
  rw [lift,cast_right]
  exact diff (sum (VariableSplitPlaceMonomialLog.mono i)
    (VariableSplitPlaceMonomialLog.pos j m (by omega)))
    (VariableSplitPlaceMonomialLog.pos (i+j) (m+1) hm) n hn

#print axioms left
#print axioms right

end
end Proofs.Beal.VariableSplitPlaceRowLog
