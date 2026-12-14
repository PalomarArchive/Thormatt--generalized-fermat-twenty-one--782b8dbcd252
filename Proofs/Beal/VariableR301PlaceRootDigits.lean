module

public import Proofs.Beal.VariableSplitPlacePack
import Mathlib.Tactic

/-! # Checked expansion of the 43rd root through two ramification blocks

The polynomial starts with 1+X. After subtracting one from its 43rd
power, the three low blocks collapse to multiples of 43³ at X⁴² = −43.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceRootDigits
open Polynomial VariableSplitPlacePack
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 1000

def digits : List ℕ := [1,1,22,36,9,19,39,24,3,29,33,3,11,24,14,21,4,23,18,10,22,42,41,13,31,15,32,41,3,9,39,29,13,3,14,9,11,34,19,6,41,1,42,30,10,13,30,38,36,27,18,33,15,14,38,8,11,13,6,11,40,18,9,2,39,24,6,23,7,41,4,24,11,8,14,4,3,33,10,30,9,23,0,11]
def B : ℕ := 2^512
def raw (n : ℕ) : ℤ :=
  (digit B (pack B digits ^ 43) n : ℤ) - if n=0 then 1 else 0

def U : ℤ[X] := (poly digits).map (Nat.castRingHom ℤ)

theorem first : U.coeff 0 = 1 ∧ U.coeff 1 = 1 := by
  rw [U,coeff_map,coeff_map,coeff,coeff]
  exact ⟨rfl,rfl⟩

theorem read (n : ℕ) : (U^43-1).coeff n = raw n := by
  rw [U,coeff_sub,coeff_one,←Polynomial.map_pow,coeff_map,
    power digits 43 B (by decide)]
  rfl

theorem blocks : ∀ i < 42, (43:ℤ)^3 ∣ (U^43-1).coeff i -
    43*(U^43-1).coeff (i+42) + 43^2*(U^43-1).coeff (i+84) := by
  have e : ∀ i : Fin 42, (43:ℤ)^3 ∣ raw i - 43*raw (i.val+42) + 43^2*raw (i.val+84) := by
    decide +kernel
  intro i hi
  rw [read,read,read]
  exact e ⟨i,hi⟩

#print axioms first
#print axioms blocks
end
end Proofs.Beal.VariableR301PlaceRootDigits
