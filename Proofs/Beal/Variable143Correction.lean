module

public import Proofs.Beal.Variable143Parity
import all Proofs.Beal.SeventeenLogDistribution
import Mathlib.Tactic

/-! # Euler factors for conductor 143

Both 13 modulo 11 and 11 modulo 13 are primitive, so the ordinary
cyclotomic unit already detects all nontrivial even characters.
-/

@[expose] public section
namespace Proofs.Beal.Variable143Correction

open Finset DirichletCharacter ZMod
open Variable143Zeta (Character)
open Variable143Parity (primitiveLog)
open SeventeenLogDistribution
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

def extra (χ : Character) : ℂ :=
  if χ.conductor = 11 then 1 - χ.primitiveCharacter (13 : ZMod χ.conductor)
  else if χ.conductor = 13 then 1 - χ.primitiveCharacter (11 : ZMod χ.conductor) else 1

def orbitLog (χ : Character) : ℂ := logSum χ

private theorem ordinary {d : ℕ} [NeZero d] (div : d ∣ 143) (hn : d ≠ 1)
    (ψ : DirichletCharacter ℂ d) :
    logSum (changeLevel div ψ) =
      (if d = 11 then 1 - ψ 13 else if d = 13 then 1 - ψ 11 else 1) * logSum ψ := by
  have h : ∀ k : Fin 144, k.val ∣ 143 → k.val ≠ 1 →
      k.val = 11 ∨ k.val = 13 ∨ k.val = 143 := by decide +kernel
  have le := Nat.le_of_dvd (by decide : 0 < 143) div
  obtain hd|hd|hd := h ⟨d,by omega⟩ div hn <;> change d = _ at hd <;> subst d
  · simpa using change_level (l := 13) (by decide : 11 ≠ 1) (by decide) ψ
  · simpa using change_level (l := 11) (by decide : 13 ≠ 1) (by decide) ψ
  · simp

theorem full_eq (χ : Character) (hn : χ ≠ 1) :
    orbitLog χ = extra χ * primitiveLog χ := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h1 := fun eq => hn (eq_one_iff_conductor_eq_one.mpr eq)
  have eq := ordinary χ.conductor_dvd_level h1 χ.primitiveCharacter
  rw [χ.changeLevel_primitiveCharacter] at eq
  exact eq

#print axioms full_eq

end
end Proofs.Beal.Variable143Correction
