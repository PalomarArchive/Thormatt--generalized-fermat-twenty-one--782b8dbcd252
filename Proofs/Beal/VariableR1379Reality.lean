module

public import Proofs.Beal.SeventeenParityValues
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Tactic

/-! # Reality of the primitive odd product

Inversion preserves the conductor. The argument applies to every finite
set of complex Dirichlet characters stable under inversion.
-/

@[expose] public section
namespace Proofs.Beal.VariableR1379Reality

open Finset DirichletCharacter
open SeventeenParityValues (firstBernoulli)
open scoped ComplexConjugate
noncomputable section
variable {N : ℕ} [NeZero N]

def primitive (χ : DirichletCharacter ℂ N) : ℂ :=
  @firstBernoulli χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter

theorem conjugate (χ : DirichletCharacter ℂ N) :
    conj (primitive χ) = primitive χ⁻¹ := by
  suffices aux : ∀ {d e : ℕ} [NeZero d] [NeZero e] (h : d = e)
      (h₁ : d ∣ N) (h₂ : e ∣ N) (α : DirichletCharacter ℂ d) (β : DirichletCharacter ℂ e),
      changeLevel h₁ α = χ → changeLevel h₂ β = χ⁻¹ →
      conj (firstBernoulli α) = firstBernoulli β by
    let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    let : NeZero (χ⁻¹).conductor := ⟨(χ⁻¹).conductor_ne_zero⟩
    exact aux χ.conductor_inv.symm χ.conductor_dvd_level (χ⁻¹).conductor_dvd_level
      χ.primitiveCharacter (χ⁻¹).primitiveCharacter χ.changeLevel_primitiveCharacter
      (χ⁻¹).changeLevel_primitiveCharacter
  intro d e _ _ h h₁ h₂ α β hα hβ
  subst e
  have eq : β = α⁻¹ := by
    apply changeLevel_injective h₁
    rw [map_inv,hα,hβ]
  rw [eq,firstBernoulli,firstBernoulli,map_div₀,map_natCast,map_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [map_mul,map_natCast]
  exact congrArg ((j.val : ℂ) * ·) (MulChar.star_apply' α j)

omit [NeZero N] in
theorem inverse_odd (χ : DirichletCharacter ℂ N) (h : χ.Odd) : (χ⁻¹).Odd := by
  change χ⁻¹ (-1) = -1
  change χ (-1) = -1 at h
  rw [← MulChar.star_apply',h,star_neg,star_one]

theorem real_product (s : Finset (DirichletCharacter ℂ N))
    (hs : ∀ χ ∈ s, χ⁻¹ ∈ s) :
    conj (∏ χ ∈ s, primitive χ) = ∏ χ ∈ s, primitive χ := by
  rw [map_prod]
  exact prod_bij (fun χ _ => χ⁻¹) hs (fun _ _ _ _ e => inv_injective e)
    (fun χ h => ⟨χ⁻¹,hs χ h,inv_inv χ⟩) (fun χ _ => conjugate χ)

theorem square (s : Finset (DirichletCharacter ℂ N))
    (hs : ∀ χ ∈ s, χ⁻¹ ∈ s) :
    ((∏ χ ∈ s, ‖primitive χ‖ : ℝ) : ℂ)^2 = (∏ χ ∈ s, primitive χ)^2 := by
  rw [←norm_prod,←Complex.ofReal_pow,←Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self,real_product s hs,sq]

#print axioms conjugate
#print axioms inverse_odd
#print axioms real_product
#print axioms square
end
end Proofs.Beal.VariableR1379Reality
