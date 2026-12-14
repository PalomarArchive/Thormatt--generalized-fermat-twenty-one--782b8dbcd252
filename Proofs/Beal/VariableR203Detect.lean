module

public import Proofs.Beal.VariableR203Principal
public import Proofs.Beal.VariableR203ClassNumber
public import Proofs.Beal.VariableR203Jacobi
import Mathlib.Tactic

/-! # The even weights of the inverted virtual classes at conductor 203

The generator fixing the seventh roots acts with eigenvalue 2^r
in weight r. The only possible even weight is 10. This uses a
nonprincipal root ideal of the Jacobi product and its eigenvalue.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203Detect
open NumberField VariableR203OrbitUnits VariableR203Jacobi
open VariableDetection VariableCover VariableLocalization
open VariableExclusion (powerClass Admissible)
noncomputable section

local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Odd 29) := ⟨by decide⟩
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {j σ : E ≃+* E} {x : Eˣ} {b : ℕ}

private def walk (σ j : E ≃+* E) : ℕ → E ≃+* E
  | 0 => j
  | n+1 => (walk σ j n).trans σ

private theorem conjugate (hj : j generator = generator^146)
    (hs : σ generator = generator^176) :
    walk σ j 14 = (IsCMField.complexConj E).toRingEquiv := by
  have h : ∀ n, walk σ j n generator = generator^(146*176^n) := by
    intro n
    induction n with
    | zero => simpa only [walk, pow_zero,mul_one] using hj
    | succ n ih =>
      change σ (walk σ j n generator) = _
      rw [ih,map_pow,hs,←pow_mul,pow_succ]
      congr 1
      ring
  have eq : IsCMField.complexConj E generator = generator⁻¹ := by
    let φ : E →+* ℂ := Classical.choice (inferInstance : Nonempty _)
    apply φ.injective
    rw [map_inv₀, IsCMField.complexEmbedding_complexConj]
    apply (Complex.inv_eq_conj _).symm
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,generator_primitive.pow_eq_one,map_one])
      (by decide : 203 ≠ 0)
  have id : (walk σ j 14).toRingHom.toRatAlgHom = (IsCMField.complexConj E).toRingHom.toRatAlgHom := by
    apply (generator_primitive.powerBasis ℚ).algHom_ext
    rw [generator_primitive.powerBasis_gen ℚ]
    change walk σ j 14 generator = IsCMField.complexConj E generator
    rw [h,eq,←mul_eq_one_iff_eq_inv₀ (generator_primitive.ne_zero (by decide)),
      ←pow_succ]
    exact (generator_primitive.pow_eq_one_iff_dvd _).mpr (by decide)
  ext t
  exact DFunLike.congr_fun id t

theorem relative_of_unit (good : Admissible 29 j x) (u : U)
    (rep : powerClass 29 x = powerClass 29 (asUnit E u)) :
    powerClass 29 x = relativeClass 29 j (u^15) := by
  have inv : powerMap 29 j.toRingHom (powerClass 29 x) = (powerClass 29 x)⁻¹ := by
    change powerClass 29 (Units.map j.toMonoidHom x) = _
    rw [←map_inv]
    exact congrArg _ (Units.ext (good.1.trans (Units.val_inv_eq_inv_val x).symm))
  have rel : relativeClass 29 j u = powerClass 29 x ^ 2 := by
    change powerClass 29 (asUnit E u / Units.map j.toMonoidHom (asUnit E u)) = _
    rw [_root_.map_div (powerClass 29) (asUnit E u) (Units.map j.toMonoidHom (asUnit E u))]
    change powerClass 29 (asUnit E u) /
      powerMap 29 j.toRingHom (powerClass 29 (asUnit E u)) = _
    rw [←rep,inv,div_inv_eq_mul,sq]
  rw [map_pow,rel,←pow_mul,show 2*15=29+1 by decide,pow_succ,VariableKernel.classes_exponent]
  exact (one_mul (powerClass 29 x)).symm

theorem trivial_of_even_unit (hj : j generator = generator^146)
    (hs : σ generator = generator^176)
    (good : Admissible 29 j x)
    (wt : powerMap 29 σ.toRingHom (powerClass 29 x) = powerClass 29 x ^ b)
    (even : b^14 ≡ 1 [MOD 29])
    (unit : ∃ u : U, powerClass 29 x = powerClass 29 (asUnit E u)) :
    powerClass 29 x = 1 := by
  obtain ⟨u,hu⟩ := unit
  have hξ : IsPrimitiveRoot (generator^7) 29 := generator_primitive.pow (by decide) (by decide)
  have hjξ : j (generator^7) = generator^7 := by
    rw [map_pow,hj,←pow_mul]
    exact pow_eq_pow_of_modEq (by decide : 146*7 ≡ 7 [MOD 203]) generator_primitive.pow_eq_one
  have real : powerMap 29 (IsCMField.complexConj E).toRingHom (powerClass 29 x) =
      powerClass 29 x := by
    rw [relative_of_unit good u hu]
    let : IsCyclotomicExtension {7*29} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ
    exact relative_conjugate j hξ hjξ (by decide : Odd 7) (by decide) _
  have action : ∀ n, powerMap 29 (walk σ j n).toRingHom (powerClass 29 x) =
      (powerClass 29 x ^ (b^n))⁻¹ := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero,pow_one,←map_inv]
      change powerClass 29 (Units.map j.toMonoidHom x) = _
      exact congrArg _ (Units.ext (good.1.trans (Units.val_inv_eq_inv_val x).symm))
    | succ n ih =>
      change powerMap 29 σ.toRingHom
        (powerMap 29 (walk σ j n).toRingHom (powerClass 29 x)) = _
      rw [ih,map_inv,map_pow,wt,←pow_mul,pow_succ']
  have h := action 14
  rw [conjugate hj hs,pow_eq_pow_of_modEq even (VariableKernel.classes_exponent _),pow_one] at h
  have symm : powerClass 29 x = (powerClass 29 x)⁻¹ := real.symm.trans h
  have sqr := eq_inv_iff_mul_eq_one.mp symm
  rw [←sq] at sqr
  have e := VariableKernel.classes_exponent (powerClass 29 x)
  rw [show 29=2*14+1 by decide,pow_succ,pow_mul,sqr,one_pow,one_mul] at e
  exact e

/-- Eigenvalue 9 corresponds to weight 10. In particular eigenvalues
1, 22 and 13 (weights 0, 26 and 18) cannot contribute. -/
theorem absent (hj : j generator = generator^146)
    (hs : σ generator = generator^176) {I : Ideal O}
    (base : Ideal.span {A} = I^29) (bad : ¬ I.IsPrincipal)
    (eigen : ∃ t : E, σ (A:E) = (A:E)^9 * t^29)
    (good : Admissible 29 j x)
    (wt : powerMap 29 σ.toRingHom (powerClass 29 x) = powerClass 29 x ^ b)
    (even : b^14 ≡ 1 [MOD 29]) (distinct : ¬ 9 ≡ b [MOD 29]) :
    powerClass 29 x = 1 :=
  trivial_of_even_unit hj hs good wt even
    (VariableR203Principal.separate VariableR203ClassNumber.exact_part.2 nonzero
      base bad σ eigen good wt distinct)

#print axioms relative_of_unit
#print axioms trivial_of_even_unit
#print axioms absent
end
end Proofs.Beal.VariableR203Detect
