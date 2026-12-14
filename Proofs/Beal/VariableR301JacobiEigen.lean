module

public import Proofs.Beal.VariableOrbitJacobiEigen
public import Proofs.Beal.VariableR301Jacobi
import Mathlib.Tactic

/-! # Two distinct eigenvalues for the virtual classes at conductor 301 -/

@[expose] public section
namespace Proofs.Beal.VariableR301JacobiEigen
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitUnits VariableR301Jacobi

def perm : Equiv.Perm (ZMod 301) where
  toFun := fun i => 218 * i
  invFun := fun i => 29 * i
  left_inv := fun i => by dsimp; rw [← mul_assoc,show (29*218 : ZMod 301) = 1 by decide,one_mul]
  right_inv := fun i => by dsimp; rw [← mul_assoc,show (218*29 : ZMod 301) = 1 by decide,one_mul]

theorem twist (k : ℕ) (hk : k=6 ∨ k=8) :
    ∀ i, weight k (perm i)*(if k=6 then 21 else 31) =
      weight k i + (weight k (perm i)*(if k=6 then 21 else 31)/43)*43 := by
  rcases hk with rfl | rfl <;> decide +kernel

theorem eigen (k : ℕ) (hk : k=6 ∨ k=8) (σ : E 301 ≃+* E 301)
    (hs : σ (generator 301) = generator 301^218) :
    ∃ x : E 301, σ (A k:E 301) = (A k:E 301)^(if k=6 then 21 else 31 : ℕ) * x^43 :=
  VariableOrbitJacobiEigen.eigen coeff (weight k) perm (fun _ => rfl)
    (twist k hk) σ hs (by decide) (nonzero k hk)

theorem first (σ : E 301 ≃+* E 301) (hs : σ (generator 301) = generator 301^218) :
    ∃ x : E 301, σ (A 6:E 301) = (A 6:E 301)^21 * x^43 := eigen 6 (Or.inl rfl) σ hs

theorem second (σ : E 301 ≃+* E 301) (hs : σ (generator 301) = generator 301^218) :
    ∃ x : E 301, σ (A 8:E 301) = (A 8:E 301)^31 * x^43 := eigen 8 (Or.inr rfl) σ hs

#print axioms first
#print axioms second

end
end Proofs.Beal.VariableR301JacobiEigen
