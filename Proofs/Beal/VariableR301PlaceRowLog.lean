module

public import Proofs.Beal.VariableR301PlaceMonomialLog
import Mathlib.Tactic

/-! # Scaled logarithms of the two quotients in each signed row -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceRowLog
open VariableR301PlaceAtoms VariableR301PlaceTable VariableR301PlaceTableMain
open VariableR301PlaceEvalLift VariableSplitSymbolJets PowerSeries
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
open scoped VariableR301GlobalField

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

variable (k : ℕ) (hk : k=7 ∨ k=9)

theorem left (i j m : ℕ) (hi : ¬7∣i) (hm : m+1<16) :
    Reads ((minus i hi).entry k hk / (plus (i+j) (m+1)).entry k hk).f
      (lift (VariableR301PlaceEvalRows.left i j m)) := by
  intro n hn
  rw [lift,cast_left]
  exact diff (VariableR301PlaceMonomialLog.neg i hi)
    (VariableR301PlaceMonomialLog.pos (i+j) (m+1) hm) n hn

theorem right (i j m : ℕ) (hm : m+1<16) :
    Reads ((VariableR301PlaceAtoms.monomial i 1).entry k hk * (plus j m).entry k hk / (plus (i+j) (m+1)).entry k hk).f
      (lift (VariableR301PlaceEvalRows.right i j m)) := by
  intro n hn
  rw [lift,cast_right]
  exact diff (sum (VariableR301PlaceMonomialLog.mono i)
    (VariableR301PlaceMonomialLog.pos j m (by omega)))
    (VariableR301PlaceMonomialLog.pos (i+j) (m+1) hm) n hn

#print axioms left
#print axioms right

end
end Proofs.Beal.VariableR301PlaceRowLog
