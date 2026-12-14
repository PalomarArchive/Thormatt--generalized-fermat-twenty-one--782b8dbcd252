module

public import Proofs.Beal.Variable161Parity
import all Proofs.Beal.SeventeenLogDistribution
import Mathlib.Tactic

/-! # Euler factors for conductor 161

Modulo sign, 7 generates modulo 23 and 23 generates modulo 7. The ordinary
cyclotomic unit already detects all nontrivial even characters.
-/

@[expose] public section
namespace Proofs.Beal.Variable161Correction

open Finset DirichletCharacter ZMod
open Variable161Zeta (Character)
open Variable161Parity (primitiveLog)
open SeventeenLogDistribution
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

def extra (χ : Character) : ℂ :=
  if χ.conductor = 23 then 1 - χ.primitiveCharacter (7 : ZMod χ.conductor)
  else if χ.conductor = 7 then 1 - χ.primitiveCharacter (23 : ZMod χ.conductor) else 1

def orbitLog (χ : Character) : ℂ := logSum χ

private theorem ordinary {d : ℕ} [NeZero d] (div : d ∣ 161) (hn : d ≠ 1)
    (ψ : DirichletCharacter ℂ d) :
    logSum (changeLevel div ψ) =
      (if d = 23 then 1 - ψ 7 else if d = 7 then 1 - ψ 23 else 1) * logSum ψ := by
  have h : ∀ k : Fin 162, k.val ∣ 161 → k.val ≠ 1 →
      k.val = 23 ∨ k.val = 7 ∨ k.val = 161 := by decide +kernel
  have le := Nat.le_of_dvd (by decide : 0 < 161) div
  obtain hd|hd|hd := h ⟨d,by omega⟩ div hn <;> change d = _ at hd <;> subst d
  · simpa using change_level (l := 7) (by decide : 23 ≠ 1) (by decide) ψ
  · simpa using change_level (l := 23) (by decide : 7 ≠ 1) (by decide) ψ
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
end Proofs.Beal.Variable161Correction
