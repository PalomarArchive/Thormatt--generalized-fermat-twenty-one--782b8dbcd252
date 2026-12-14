module

public import Proofs.Beal.VariableR301PlaceEvalRows
import Mathlib.Tactic

/-! # Interpreting each slot of the executable logarithmic tables -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceEvalLift
open VariableR301PlaceEvalRows VariableR301PlaceCertificate VariableR301PlaceTable
  VariableR301PlaceTableMain
set_option maxHeartbeats 1100000

theorem cast_base (d i : ℕ) :
    (base d i:Z)=((1+(d:Z)*1208^i)^42-1)*1805 := by
  rw [base,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,ZMod.natCast_mod,
    Nat.cast_add,Nat.cast_mul,ZMod.natCast_mod,Nat.cast_pow]
  push_cast
  rw [show (1848:Z)= -1 by decide,←sub_eq_add_neg]

theorem neg_zero (i : ℕ) : (neg i 0:Z)=((1-1208^i)^42-1)*1805 := by
  rw [neg,ite_eq_left rfl,cast_base,Nat.cast_ofNat,show (1848:Z)= -1 by decide,
    neg_one_mul,←sub_eq_add_neg]

theorem pos_zero (i m : ℕ) : (pos i m 0:Z)=((1+1208^i)^42-1)*1805 := by
  rw [pos,ite_eq_left rfl,cast_base,Nat.cast_one,one_mul]

theorem mon_zero (i : ℕ) : (mon i 0:Z)=0 := by rw [mon,ite_eq_left rfl,Nat.cast_zero]

theorem slot (a n : ℕ) (hn : n≤93) : coeff a n=(unpack a)[n]?.getD 0 := by
  have l : n<94 := by omega
  simp [coeff,unpack,l]

theorem neg_pos (i n : ℕ) (hn : 0<n) (h : n≤93) :
    neg i n=(minus i)[n]?.getD 0 := by
  rw [neg,ite_eq_right hn.ne',minus,slot _ _ h]

theorem pos_pos (i m n : ℕ) (hn : 0<n) (h : n≤93) :
    pos i m n=(plus i m)[n]?.getD 0 := by
  rw [pos,ite_eq_right hn.ne',plus,slot _ _ h]

theorem mon_pos (i n : ℕ) (hn : 0<n) (h : n≤93) :
    mon i n=mono[n]?.getD 0 := by
  rw [mon,ite_eq_right hn.ne',slot _ _ h]
  rfl

theorem cast_left (i j m n : ℕ) :
    (left i j m n:Z)=(neg i n:Z)-pos (i+j) (m+1) n := by
  rw [left,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,show (1848:Z)= -1 by decide,
    neg_one_mul,←sub_eq_add_neg]

theorem cast_right (i j m n : ℕ) :
    (right i j m n:Z)=(mon i n:Z)+pos j m n-pos (i+j) (m+1) n := by
  rw [right,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    show (1848:Z)= -1 by decide,neg_one_mul,←sub_eq_add_neg]

#print axioms cast_base
#print axioms neg_pos
#print axioms pos_pos
#print axioms mon_pos
end Proofs.Beal.VariableR301PlaceEvalLift
