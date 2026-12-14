module

public import Proofs.Beal.VariableSplitPlacePackedLog
public import Proofs.Beal.VariableSplitPlaceEvalLift
public import Proofs.Beal.VariableSplitPlacePairs
import Mathlib.Tactic

/-! # Logarithm tables for the three kinds of factors -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceMonomialLog
open VariableR203OrbitUnits VariableSplitPlaceAtoms VariableSplitPlaceTable VariableSplitPlaceTableMain
open VariableSplitPlaceEvalLift Polynomial
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

theorem bin_zero (d : ℤ) (m : ℕ) : (bin d m).coeff 0 = 1+d := by
  rw [bin,coeff_add,coeff_C_mul,coeff_zero_eq_eval_zero (_ ^ m),eval_pow,
    ←coeff_zero_eq_eval_zero,VariableSplitPlaceRootDigits.first.1]
  simp

theorem mono (i : ℕ) : Reads (VariableSplitPlaceAtoms.monomial i 1).entry.f (lift (VariableSplitPlaceEvalRows.mon i)) := by
  apply VariableSplitPlaceLog.reads _ (VariableSplitPlacePackedLog.mono i)
  · rw [mon_zero,mon,pow_one,coeff_C_mul,VariableSplitPlaceRootDigits.first.1,mul_one,
      Int.cast_pow,Int.cast_ofNat,pow_right_comm,show (645:Z)^28=1 by decide +kernel]
    simp
  · intro n hn h
    rw [mon_pos i n hn h,VariableSplitPlacePackedLog.coeff_Q]

theorem neg (i : ℕ) (hi : ¬7 ∣ i) :
    Reads (minus i hi).entry.f (lift (VariableSplitPlaceEvalRows.neg i)) := by
  apply VariableSplitPlaceLog.reads _ (VariableSplitPlacePackedLog.minus i hi)
  · rw [neg_zero,bin_zero,Int.cast_add,Int.cast_one,Int.cast_neg,Int.cast_pow,Int.cast_ofNat,
      ←sub_eq_add_neg]
  · intro n hn h
    rw [neg_pos i n hn h,VariableSplitPlacePackedLog.coeff_Q]

theorem pos (i m : ℕ) (hm : m<29) :
    Reads (plus i m).entry.f (lift (VariableSplitPlaceEvalRows.pos i m)) := by
  apply VariableSplitPlaceLog.reads _ (VariableSplitPlacePackedLog.plus i m hm)
  · rw [pos_zero,bin_zero,Int.cast_add,Int.cast_one,Int.cast_pow,Int.cast_ofNat]
  · intro n hn h
    rw [pos_pos i m n hn h,VariableSplitPlacePackedLog.coeff_Q]

#print axioms mono
#print axioms neg
#print axioms pos

end
end Proofs.Beal.VariableSplitPlaceMonomialLog
