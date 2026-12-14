module

public import Proofs.Beal.VariableR301PlaceLog
public import Proofs.Beal.VariableR301PlaceRecurrence
public import Proofs.Beal.VariableR301PlaceLookup
import Mathlib.Tactic

/-! # From the kernel-checked tables to the signed binomial derivatives -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlacePackedLog
open VariableR301PlaceAtoms VariableR301PlaceTable VariableR301PlaceCheck VariableR301PlaceLog
open VariableSplitPlacePack VariableR301PlaceRootDigits
open VariableR301PlaceRecurrence (q relation)
open Polynomial
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

def Q (s : List ℕ) := (poly s).map (Nat.castRingHom ℤ)

theorem coeff_Q (s : List ℕ) (n : ℕ) : ((Q s).coeff n:Z) = (s[n]?.getD 0:Z) := by
  rw [Q,coeff_map,VariableSplitPlacePack.coeff]
  simp

theorem reduce (d : ℤ) : (((d % 1849).toNat:ℕ):Z) = (d:Z) := by
  rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega),show (1849:ℤ)=((43^2:ℕ):ℤ) by decide,
    ZMod.intCast_mod]

theorem power (m n : ℕ) : ((VariableR301PlaceRootDigits.U^m).coeff n:Z) = ((q m).coeff n:Z) := by
  rw [VariableR301PlaceRootDigits.U,←Polynomial.map_pow,coeff_map,q]
  simp

theorem product (m n : ℕ) (s : List ℕ) :
    ((VariableR301PlaceRootDigits.U^m * Q s).coeff n:Z) =
      ((q m * poly s).coeff n:Z) := by
  rw [VariableR301PlaceRootDigits.U,←Polynomial.map_pow,Q,←Polynomial.map_mul,coeff_map,q]
  simp

theorem signed {m : ℕ} (hm : m<16) (d : ℤ) {s : List ℕ}
    (v : Valid 1 (d%1849).toNat m s) : Derivative (bin d m) (Q s) := by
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

theorem plus (i m : ℕ) (hm : m<16) :
    Derivative (bin (1208^i) m) (Q (VariableR301PlaceCertificate.plus i m)) :=
  signed hm _ (VariableR301PlaceLookup.plus i m hm)

theorem minus (i : ℕ) (hi : ¬7∣i) :
    Derivative (bin (-(1208^i)) 1) (Q (VariableR301PlaceCertificate.minus i)) :=
  signed (by decide) _ (VariableR301PlaceLookup.minus i hi)

theorem mono (i : ℕ) :
    Derivative (mon i 1) (Q VariableR301PlaceCertificate.mono) := by
  intro n hn
  have e := relation (by decide) VariableR301PlaceLookup.mono n hn
  simp only [Nat.cast_zero,zero_mul,zero_add,Nat.cast_one,one_mul,mul_one] at e
  rw [mon,mul_assoc,coeff_C_mul,coeff_C_mul,Int.cast_mul,Int.cast_mul,product,power,e]
  ring

#print axioms plus
#print axioms minus
#print axioms mono

end
end Proofs.Beal.VariableR301PlacePackedLog
