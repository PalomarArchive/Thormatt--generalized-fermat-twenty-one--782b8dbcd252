module

public import Proofs.Beal.VariableR301PlaceVerified
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Reading signed derivative rows with arbitrary seventh-root exponents -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceLookup
open VariableR301PlaceCheck
set_option maxHeartbeats 800000

private theorem reduced (i : ℕ) :
    (1208^i:ℤ)%1849 = (1208^(i%7):ℤ)%1849 := by
  apply (ZMod.intCast_eq_intCast_iff' _ _ 1849).mp
  rw [Int.cast_pow,Int.cast_pow,Int.cast_ofNat]
  exact pow_eq_pow_mod i (by decide : (1208:ZMod 1849)^7=1)

private theorem neg_reduced (i : ℕ) :
    (-(1208^i:ℤ))%1849 = (-(1208^(i%7):ℤ))%1849 := by
  apply (ZMod.intCast_eq_intCast_iff' _ _ 1849).mp
  rw [Int.cast_neg,Int.cast_neg]
  exact congrArg Neg.neg ((ZMod.intCast_eq_intCast_iff' _ _ 1849).mpr (reduced i))

theorem mono : Valid 0 1 1 VariableR301PlaceCertificate.mono :=
  VariableR301PlaceVerified.monomial

theorem minus (i : ℕ) (hi : ¬7 ∣ i) :
    Valid 1 ((-(1208^i:ℤ))%1849).toNat 1 (VariableR301PlaceCertificate.minus i) := by
  have t : VariableR301PlaceCertificate.minus i =
      VariableR301PlaceCertificate.minus (i%7) := by
    simp [VariableR301PlaceCertificate.minus]
  rw [t,neg_reduced]
  exact VariableR301PlaceVerified.negative ⟨i%7,by omega⟩
    (show i%7≠0 from mt Nat.dvd_of_mod_eq_zero hi)

theorem plus (i m : ℕ) (hm : m<16) :
    Valid 1 ((1208^i:ℤ)%1849).toNat m (VariableR301PlaceCertificate.plus i m) := by
  have t : VariableR301PlaceCertificate.plus i m =
      VariableR301PlaceCertificate.plus (i%7) m := by
    simp [VariableR301PlaceCertificate.plus]
  rw [t,reduced]
  exact VariableR301PlaceVerified.positive (i%7) m (by omega) hm

#print axioms mono
#print axioms minus
#print axioms plus
end Proofs.Beal.VariableR301PlaceLookup
