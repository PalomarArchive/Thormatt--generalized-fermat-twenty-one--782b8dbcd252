module

public import Proofs.Beal.VariableSplitPlaceCheck
public import Proofs.Beal.VariableSplitPlaceAtoms
import Mathlib.Tactic

/-! # A packed derivative check implies the truncated differential identity -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceRecurrence
open VariableR203OrbitUnits VariableSplitPlaceCheck VariableSplitPlacePack
open VariableSplitPlaceRootDigits (digits)
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

set_option exponentiation.threshold 1000

abbrev Z := ZMod (29^2)

def q (m : ℕ) : ℕ[X] := poly digits ^ m

theorem read {a b i : ℕ} (h : a ≡ b [MOD radix^76]) (hi : i≤75) :
    digit radix a i = digit radix b i := by
  have h' : a ≡ b [MOD radix^i*radix] := by
    rw [← pow_succ]
    exact h.of_dvd (pow_dvd_pow radix (by omega))
  rw [digit,digit,←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,]
  exact congrArg (fun x => x / radix^i) (show a % (radix^i*radix) = b % (radix^i*radix) from h')

theorem limit {m : ℕ} (hm : m<29) : (q m).eval 1 < 2^280 := by
  rw [q,eval_pow,VariableSplitPlacePack.eval]
  refine lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show m≤28 by omega)) ?_
  decide

theorem digit_q {m : ℕ} (hm : m<29) {i : ℕ} (hi : i≤75) :
    digit radix (power m) i = (q m).coeff i := by
  rw [unpack (B:=radix) ((limit hm).trans (by decide : 2^280 < radix))]
  apply read _ hi
  rw [q,eval_pow,VariableSplitPlacePack.eval]
  exact Nat.mod_modEq _ _

theorem digit_mul {m : ℕ} (hm : m<29) {s : List ℕ} (hs : pack 1 s < 65536)
    {i : ℕ} (hi : i≤75) : digit radix (power m * pack radix s) i =
      (q m * poly s).coeff i := by
  have e : (q m * poly s).eval 1 < radix := by
    rw [eval_mul,VariableSplitPlacePack.eval]
    exact (Nat.mul_le_mul (limit hm).le hs.le).trans_lt (by decide)
  rw [unpack e,eval_mul,VariableSplitPlacePack.eval]
  apply read _ hi
  rw [q,eval_pow,VariableSplitPlacePack.eval]
  exact (Nat.mod_modEq _ _).mul_right _

theorem relation {b d m : ℕ} {s : List ℕ} (hm : m<29) (h : Valid b d m s)
    (i : ℕ) (hi : i ≤ 75) :
    (b:Z) * (s[i]?.getD 0:Z) + d * ((q m * poly s).coeff i:Z) =
      i*(d:Z) * ((q m).coeff i:Z) := by
  have e := h.2.2 ⟨i,by omega⟩
  simp only [digit_mul hm h.2.1 hi,digit_q hm hi] at e
  rw [←Nat.cast_mul,←Nat.cast_mul,←Nat.cast_add,←Nat.cast_mul,←Nat.cast_mul,
    ZMod.natCast_eq_natCast_iff]
  exact e

#print axioms relation

end
end Proofs.Beal.VariableSplitPlaceRecurrence
