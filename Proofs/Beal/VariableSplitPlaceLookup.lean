module

public import Proofs.Beal.VariableSplitPlaceVerified
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Reading signed derivative rows with arbitrary seventh-root exponents -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceLookup
open VariableSplitPlaceCheck
set_option maxHeartbeats 800000

private theorem reduced (i : ℕ) :
    (645^i:ℤ)%841 = (645^(i%7):ℤ)%841 := by
  apply (ZMod.intCast_eq_intCast_iff' _ _ 841).mp
  rw [Int.cast_pow,Int.cast_pow,Int.cast_ofNat]
  exact pow_eq_pow_mod i (by decide : (645:ZMod 841)^7=1)

private theorem neg_reduced (i : ℕ) :
    (-(645^i:ℤ))%841 = (-(645^(i%7):ℤ))%841 := by
  apply (ZMod.intCast_eq_intCast_iff' _ _ 841).mp
  rw [Int.cast_neg,Int.cast_neg]
  exact congrArg Neg.neg ((ZMod.intCast_eq_intCast_iff' _ _ 841).mpr (reduced i))

theorem mono : Valid 0 1 1 VariableSplitPlaceCertificate.mono :=
  VariableSplitPlaceVerified.monomial

theorem minus (i : ℕ) (hi : ¬7 ∣ i) :
    Valid 1 ((-(645^i:ℤ))%841).toNat 1 (VariableSplitPlaceCertificate.minus i) := by
  have t : VariableSplitPlaceCertificate.minus i =
      VariableSplitPlaceCertificate.minus (i%7) := by
    simp [VariableSplitPlaceCertificate.minus]
  rw [t,neg_reduced]
  exact VariableSplitPlaceVerified.negative ⟨i%7,by omega⟩
    (show i%7≠0 from mt Nat.dvd_of_mod_eq_zero hi)

theorem plus (i m : ℕ) (hm : m<29) :
    Valid 1 ((645^i:ℤ)%841).toNat m (VariableSplitPlaceCertificate.plus i m) := by
  have t : VariableSplitPlaceCertificate.plus i m =
      VariableSplitPlaceCertificate.plus (i%7) m := by
    simp [VariableSplitPlaceCertificate.plus]
  rw [t,reduced]
  exact VariableSplitPlaceVerified.positive (i%7) m (by omega) hm

#print axioms mono
#print axioms minus
#print axioms plus
end Proofs.Beal.VariableSplitPlaceLookup
