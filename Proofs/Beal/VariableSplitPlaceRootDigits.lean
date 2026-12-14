module

public import Proofs.Beal.VariableSplitPlacePack
import Mathlib.Tactic

/-! # Checked expansion of the 29th root through two ramification blocks

The polynomial starts with 1+X. After subtracting one from its 29th
power, the three low blocks collapse to multiples of 29³ at X²⁸ = −29.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceRootDigits
open Polynomial VariableSplitPlacePack
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 1000

def digits : List ℕ := [1,1,15,5,23,22,23,24,3,10,1,8,20,6,17,5,13,11,28,3,19,23,5,4,5,6,27,1,28,11,27,4,13,24,5,11,3,17,26,27,25,0,14,24,22,21,0,18,21,24,8,26,5,24,24,16]
def B : ℕ := 2^280
def raw (n : ℕ) : ℤ :=
  (digit B (pack B digits ^ 29) n : ℤ) - if n=0 then 1 else 0

def U : ℤ[X] := (poly digits).map (Nat.castRingHom ℤ)

theorem first : U.coeff 0 = 1 ∧ U.coeff 1 = 1 := by
  rw [U,coeff_map,coeff_map,coeff,coeff]
  exact ⟨rfl,rfl⟩

theorem read (n : ℕ) : (U^29-1).coeff n = raw n := by
  rw [U,coeff_sub,coeff_one,←Polynomial.map_pow,coeff_map,
    power digits 29 B (by decide)]
  rfl

theorem blocks : ∀ i < 28, (29:ℤ)^3 ∣ (U^29-1).coeff i -
    29*(U^29-1).coeff (i+28) + 29^2*(U^29-1).coeff (i+56) := by
  have e : ∀ i : Fin 28, (29:ℤ)^3 ∣ raw i - 29*raw (i.val+28) + 29^2*raw (i.val+56) := by
    decide +kernel
  intro i hi
  rw [read,read,read]
  exact e ⟨i,hi⟩

#print axioms first
#print axioms blocks
end
end Proofs.Beal.VariableSplitPlaceRootDigits
