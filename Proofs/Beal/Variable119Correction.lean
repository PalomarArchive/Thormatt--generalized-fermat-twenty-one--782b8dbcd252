module

public import Proofs.Beal.Variable119Parity
import all Proofs.Beal.SeventeenLogDistribution
import Mathlib.Tactic

/-! # Euler factors for conductor 119

Both 17 modulo 7 and 7 modulo 17 are primitive, so the ordinary
cyclotomic unit already detects all nontrivial even characters.
-/

@[expose] public section
namespace Proofs.Beal.Variable119Correction

open Finset DirichletCharacter ZMod
open Variable119Zeta (Character)
open Variable119Parity (primitiveLog)
open SeventeenLogDistribution
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

def extra (χ : Character) : ℂ :=
  if χ.conductor = 7 then 1 - χ.primitiveCharacter (17 : ZMod χ.conductor)
  else if χ.conductor = 17 then 1 - χ.primitiveCharacter (7 : ZMod χ.conductor) else 1

def orbitLog (χ : Character) : ℂ := logSum χ

private theorem ordinary {d : ℕ} [NeZero d] (div : d ∣ 119) (hn : d ≠ 1)
    (ψ : DirichletCharacter ℂ d) :
    logSum (changeLevel div ψ) =
      (if d = 7 then 1 - ψ 17 else if d = 17 then 1 - ψ 7 else 1) * logSum ψ := by
  have h : ∀ k : Fin 120, k.val ∣ 119 → k.val ≠ 1 →
      k.val = 7 ∨ k.val = 17 ∨ k.val = 119 := by decide +kernel
  have le := Nat.le_of_dvd (by decide : 0 < 119) div
  obtain hd|hd|hd := h ⟨d,by omega⟩ div hn <;> change d = _ at hd <;> subst d
  · simpa using change_level (l := 17) (by decide : 7 ≠ 1) (by decide) ψ
  · simpa using change_level (l := 7) (by decide : 17 ≠ 1) (by decide) ψ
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
end Proofs.Beal.Variable119Correction
