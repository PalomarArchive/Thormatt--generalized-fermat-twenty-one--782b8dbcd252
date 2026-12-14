module

public import Proofs.Beal.VariableOrbitEvenUnit
public import Proofs.Beal.VariableOrbitSeparatePair
public import Proofs.Beal.VariableR301JacobiEigen
public import Proofs.Beal.VariableR301JacobiClass
public import Proofs.Beal.VariableR301ClassNumber
import Mathlib.Tactic

/-! # The three missing even weights at conductor 301 -/

@[expose] public section
namespace Proofs.Beal.VariableR301Detect
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitUnits VariableDetection VariableLocalization
open VariableExclusion (Admissible powerClass)
open VariableR301Jacobi (A nonzero)
open scoped VariableR301Jacobi
open VariableR301JacobiClass (witness)
open VariableR301JacobiEigen (first second)
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local instance : Fact (Odd 43) := ⟨by decide⟩
variable {j σ : E 301 ≃+* E 301} {x : (E 301)ˣ} {b : ℕ}

theorem absent (hj : j (generator 301) = generator 301^216)
    (hs : σ (generator 301) = generator 301^218)
    (good : Admissible 43 j x)
    (wt : powerMap 43 σ.toRingHom (powerClass 43 x) = powerClass 43 x ^ b)
    (even : b^21 ≡ 1 [MOD 43]) (left : ¬ 21 ≡ b [MOD 43])
    (right : ¬ 31 ≡ b [MOD 43]) : powerClass 43 x = 1 := by
  obtain ⟨I,hI,nI⟩ := witness 6 (Or.inl rfl)
  obtain ⟨J,hJ,nJ⟩ := witness 8 (Or.inr rfl)
  exact VariableOrbitEvenUnit.trivial_of_even_unit (show 301=7*43 by decide)
    (by decide) (by decide) (by decide) (by decide) hj hs good wt even
    (VariableOrbitSeparatePair.separate_exact VariableR301ClassNumber.valuation.2
      (nonzero 6 (Or.inl rfl)) hI nI (nonzero 8 (Or.inr rfl)) hJ nJ σ
      (first σ hs) (second σ hs) (by decide) good wt left right)

theorem missing (hj : j (generator 301) = generator 301^216)
    (hs : σ (generator 301) = generator 301^218)
    (good : Admissible 43 j x) (w : b=1 ∨ b=41 ∨ b=25)
    (wt : powerMap 43 σ.toRingHom (powerClass 43 x) = powerClass 43 x ^ b) :
    powerClass 43 x = 1 := by
  apply absent hj hs good wt <;> rcases w with rfl|rfl|rfl <;> decide

#print axioms absent
#print axioms missing

end
end Proofs.Beal.VariableR301Detect
