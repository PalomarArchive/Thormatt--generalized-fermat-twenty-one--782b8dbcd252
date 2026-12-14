module

public import Proofs.Beal.VariableSplitPlaceLog
public import Proofs.Beal.VariableSplitPlaceRecurrence
public import Proofs.Beal.VariableSplitPlaceLookup
import Mathlib.Tactic

/-! # From the kernel-checked tables to the signed binomial derivatives -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlacePackedLog
open VariableR203OrbitUnits VariableSplitPlaceAtoms VariableSplitPlaceTable VariableSplitPlaceCheck VariableSplitPlaceLog
open VariableSplitPlacePack VariableSplitPlaceRootDigits
open VariableSplitPlaceRecurrence (q relation)
open Polynomial
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

def Q (s : List ℕ) := (poly s).map (Nat.castRingHom ℤ)

theorem coeff_Q (s : List ℕ) (n : ℕ) : ((Q s).coeff n:Z) = (s[n]?.getD 0:Z) := by
  rw [Q,coeff_map,VariableSplitPlacePack.coeff]
  simp

theorem reduce (d : ℤ) : (((d % 841).toNat:ℕ):Z) = (d:Z) := by
  rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega),show (841:ℤ)=((29^2:ℕ):ℤ) by decide,
    ZMod.intCast_mod]

theorem power (m n : ℕ) : ((VariableSplitPlaceRootDigits.U^m).coeff n:Z) = ((q m).coeff n:Z) := by
  rw [VariableSplitPlaceRootDigits.U,←Polynomial.map_pow,coeff_map,q]
  simp

theorem product (m n : ℕ) (s : List ℕ) :
    ((VariableSplitPlaceRootDigits.U^m * Q s).coeff n:Z) =
      ((q m * poly s).coeff n:Z) := by
  rw [VariableSplitPlaceRootDigits.U,←Polynomial.map_pow,Q,←Polynomial.map_mul,coeff_map,q]
  simp

theorem signed {m : ℕ} (hm : m<29) (d : ℤ) {s : List ℕ}
    (v : Valid 1 (d%841).toNat m s) : Derivative (bin d m) (Q s) := by
  intro n hn
  have e := relation hm v n hn
  rw [reduce,Nat.cast_one,one_mul] at e
  rw [bin,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_add,coeff_C_mul,
    Int.cast_add,Int.cast_mul,coeff_Q,product,Int.cast_add,Int.cast_mul,power,coeff_one]
  split
  · subst n
    simpa using e
  · rw [Int.cast_zero,zero_add,e]
    ring

theorem plus (i m : ℕ) (hm : m<29) :
    Derivative (bin (645^i) m) (Q (VariableSplitPlaceCertificate.plus i m)) :=
  signed hm _ (VariableSplitPlaceLookup.plus i m hm)

theorem minus (i : ℕ) (hi : ¬7∣i) :
    Derivative (bin (-(645^i)) 1) (Q (VariableSplitPlaceCertificate.minus i)) :=
  signed (by decide) _ (VariableSplitPlaceLookup.minus i hi)

theorem mono (i : ℕ) :
    Derivative (mon i 1) (Q VariableSplitPlaceCertificate.mono) := by
  intro n hn
  have e := relation (by decide) VariableSplitPlaceLookup.mono n hn
  simp only [Nat.cast_zero,zero_mul,zero_add,Nat.cast_one,one_mul,mul_one] at e
  rw [mon,mul_assoc,coeff_C_mul,coeff_C_mul,Int.cast_mul,Int.cast_mul,product,power,e]
  ring

#print axioms plus
#print axioms minus
#print axioms mono

end
end Proofs.Beal.VariableSplitPlacePackedLog
