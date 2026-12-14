module

public import Proofs.Beal.VariableSplitThirdChain
import Mathlib.Tactic

/-! # Tame conjugation and the rotation sum at any natural exponent -/

@[expose] public section
namespace Proofs.Beal.VariableSplitTameSeries
open VariableSplitThirdChain
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 6000

variable {J H : Type*} [CommGroup J] [Group H] (ρ : J →* J)

/-- In multiplicative notation this operator is the product of the
first g iterates, starting with the identity. -/
def series : ℕ → J →* J
  | 0 => 1
  | g+1 => MonoidHom.id J * ρ.comp (series g)

theorem step (g : ℕ) (x : J) : series ρ (g+1) x = x * ρ (series ρ g x) := rfl

theorem commute (g : ℕ) : Function.Commute (series ρ g) ρ := by
  intro x
  induction g with
  | zero => exact (map_one ρ).symm
  | succ g ih => rw [step,step,ih,map_mul]

theorem telescope (g : ℕ) (x : J) : D ρ (series ρ g x) = x / ρ^[g] x := by
  induction g with
  | zero =>
    change D ρ 1 = x / x
    rw [map_one,div_self']
  | succ g ih =>
    rw [step,map_mul,D_rotate,ih,map_div,D_apply,Function.iterate_succ_apply']
    exact div_mul_div_cancel ..

variable (χ : J →* H) (inv : ∀ x, χ (ρ x) = χ x)
include inv

theorem value (g : ℕ) (x : J) : χ (series ρ g x) = χ x ^ g := by
  induction g with
  | zero => exact (map_one χ).trans (pow_zero _).symm
  | succ g ih => rw [step,map_mul,inv,ih,pow_succ']

/-- At each cancelled rotation difference, compose the conjugating
homomorphism with the series. This raises the invariant character to g. -/
theorem relation (inj : Function.Injective (D ρ)) (g n : ℕ) (δ : J →* J)
    (conj : ∀ z, δ (ρ z) = ρ^[g] (δ z)) (x y : J)
    (e : δ ((D ρ)^[n] x) = (D ρ)^[n] y) : χ (δ x)^(g^n : ℕ) = χ y := by
  induction n generalizing δ with
  | zero =>
    change δ x = y at e
    rw [pow_zero,pow_one,e]
  | succ n ih =>
    let τ := (series ρ g).comp δ
    have c (z : J) : τ (ρ z) = ρ^[g] (τ z) := by
      dsimp only [τ,MonoidHom.comp_apply]
      rw [conj]
      exact (commute ρ g).iterate_right g (δ z)
    have h (z : J) : D ρ (τ z) = δ (D ρ z) := by
      dsimp only [τ,MonoidHom.comp_apply]
      rw [telescope,D_apply,map_div,conj]
    have b : τ ((D ρ)^[n] x) = (D ρ)^[n] y := by
      apply inj
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at e
      rw [h,e]
    have r := ih τ c b
    change χ (series ρ g (δ x)) ^ (g^n : ℕ) = χ y at r
    rw [value ρ χ inv,←pow_mul,←pow_succ'] at r
    exact r

#print axioms telescope
#print axioms value
#print axioms relation

end
end Proofs.Beal.VariableSplitTameSeries
