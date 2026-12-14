module

public import Proofs.Beal.VariableConductorQuadratic
public import Proofs.Beal.VariableConductorMinkowski
import Mathlib.Tactic

/-! # Initial ideal relations at two and twenty-three

Two coprime factorizations yield a cube root and a square root of
principal ideals in the imaginary model. The input norm values can be
checked by the same finite arithmetic as the other principal relations.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorSeeds
open NumberField VariableConductorMinkowski VariableConductorQuadratic
noncomputable section
set_option maxHeartbeats 1200000

variable {F : Type*} [Field F] [NumberField F]

private theorem extract {x y z : 𝓞 F} {k n : ℕ} (pos : k ≠ 0) (div : k ∣ 6)
    (cop : IsCoprime x y) (eq : x*y = z^k) (hn : (Algebra.norm ℤ x).natAbs = n^k) :
    ∃ I : Ideal (𝓞 F), Ideal.absNorm I = n ∧ Good I := by
  have gcd := Ideal.isCoprime_iff_gcd.mp ((Ideal.isCoprime_span_singleton_iff _ _).mpr cop)
  have power : Ideal.span {x} * Ideal.span {y} = (Ideal.span {z})^k := by
    rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_pow,eq]
  obtain ⟨I,hi⟩ := exists_associated_pow_of_mul_eq_pow (gcd ▸ isUnit_one) power
  have span := associated_iff_eq.mp hi
  refine ⟨I,?_,?_⟩
  · apply Nat.pow_left_injective pos
    change Ideal.absNorm I ^ k = n ^ k
    rw [←map_pow,span,Ideal.absNorm_span_singleton,hn]
  · obtain ⟨r,hr⟩ := div
    rw [Good,hr,pow_mul,span,Ideal.span_singleton_pow]
    exact ⟨_,rfl⟩

variable (m : Model F false)

theorem seed32 (hn : (Algebra.norm ℤ (m.v+1)).natAbs = 2^15) :
    ∃ I : Ideal (𝓞 F), Ideal.absNorm I = 32 ∧ Good I := by
  have eq : (m.v+1)*(2-m.v) = 2^3 := by
    have h : m.v^2 - 1*m.v + 6 = 0 := m.quadratic
    linear_combination -h
  have cop : IsCoprime (m.v+1) (2-m.v) := by
    refine ⟨3-(2-m.v),3,?_⟩
    linear_combination -eq
  exact extract (by decide) (by decide) cop eq hn

theorem seed23 (hn : (Algebra.norm ℤ (m.w+m.w^3+m.w^4)).natAbs = 23^2) :
    ∃ I : Ideal (𝓞 F), Ideal.absNorm I = 23 ∧ Good I := by
  let x := m.w+m.w^3+m.w^4
  let y := 13*m.w^4+22*m.w^3-58*m.w^2-65*m.w+63
  have eq : x*y = (2*m.v-1)^2 := by
    have h : m.v^2 - 1*m.v + 6 = 0 := m.quadratic
    dsimp only [x,y]
    linear_combination (13*m.w^3+22*m.w^2-6*m.w+23)*m.trace - 4*h
  have cop : IsCoprime x y := by
    refine ⟨421*m.w^4+414*m.w^3-1858*m.w^2-1153*m.w+1855,8,?_⟩
    dsimp only [x,y]
    linear_combination (421*m.w^3+414*m.w^2-174*m.w+503)*m.trace
  exact extract (by decide) (by decide) cop eq hn

#print axioms seed32
#print axioms seed23

end
end Proofs.Beal.VariableConductorSeeds
