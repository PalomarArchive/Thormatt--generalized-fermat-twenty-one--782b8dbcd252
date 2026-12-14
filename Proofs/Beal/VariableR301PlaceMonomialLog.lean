module

public import Proofs.Beal.VariableR301PlacePackedLog
public import Proofs.Beal.VariableR301PlaceEvalLift
public import Proofs.Beal.VariableR301PlacePairs
import Mathlib.Tactic

/-! # Logarithm tables for the three kinds of factors -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceMonomialLog
open VariableR301PlaceAtoms VariableR301PlaceTable VariableR301PlaceTableMain
open VariableR301PlaceEvalLift Polynomial
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
open scoped VariableR301GlobalField

theorem bin_zero (d : ℤ) (m : ℕ) : (bin d m).coeff 0 = 1+d := by
  rw [bin,coeff_add,coeff_C_mul,coeff_zero_eq_eval_zero (_ ^ m),eval_pow,
    ←coeff_zero_eq_eval_zero,VariableR301PlaceRootDigits.first.1]
  simp

theorem mono (i : ℕ) : Reads ((VariableR301PlaceAtoms.monomial i 1).entry 9 (.inr rfl)).f (lift (VariableR301PlaceEvalRows.mon i)) := by
  apply VariableR301PlaceLog.reads _ (VariableR301PlacePackedLog.mono i)
  · rw [mon_zero,mon,pow_one,coeff_C_mul,VariableR301PlaceRootDigits.first.1,mul_one,
      Int.cast_pow,Int.cast_ofNat,pow_right_comm,show (1208:Z)^42=1 by decide +kernel]
    simp
  · intro n hn h
    rw [mon_pos i n hn h,VariableR301PlacePackedLog.coeff_Q]

theorem neg (i : ℕ) (hi : ¬7 ∣ i) :
    Reads ((minus i hi).entry 9 (.inr rfl)).f (lift (VariableR301PlaceEvalRows.neg i)) := by
  apply VariableR301PlaceLog.reads _ (VariableR301PlacePackedLog.minus i hi)
  · rw [neg_zero,bin_zero,Int.cast_add,Int.cast_one,Int.cast_neg,Int.cast_pow,Int.cast_ofNat,
      ←sub_eq_add_neg]
  · intro n hn h
    rw [neg_pos i n hn h,VariableR301PlacePackedLog.coeff_Q]

theorem pos (i m : ℕ) (hm : m<16) :
    Reads ((plus i m).entry 9 (.inr rfl)).f (lift (VariableR301PlaceEvalRows.pos i m)) := by
  apply VariableR301PlaceLog.reads _ (VariableR301PlacePackedLog.plus i m hm)
  · rw [pos_zero,bin_zero,Int.cast_add,Int.cast_one,Int.cast_pow,Int.cast_ofNat]
  · intro n hn h
    rw [pos_pos i m n hn h,VariableR301PlacePackedLog.coeff_Q]

#print axioms mono
#print axioms neg
#print axioms pos

end
end Proofs.Beal.VariableR301PlaceMonomialLog
