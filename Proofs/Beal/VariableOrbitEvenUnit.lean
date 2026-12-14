module

public import Proofs.Beal.VariableOrbitJacobi
public import Proofs.Beal.VariableDetection
import Mathlib.Tactic

/-! # A test for inverted unit classes of even weight -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitEvenUnit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableOrbitUnits VariableDetection VariableLocalization
open VariableExclusion (powerClass Admissible)
variable {N q : ℕ} [NeZero N] [IsCMField (E N)]

private def walk (σ j : (E N) ≃+* (E N)) : ℕ → (E N) ≃+* (E N)
  | 0 => j
  | n+1 => (walk σ j n).trans σ

private theorem conjugate {j σ : (E N) ≃+* (E N)} {a c m : ℕ} (neg : N∣a*c^m+1) (hj : j (generator N) = (generator N)^a)
    (hs : σ (generator N) = (generator N)^c) :
    walk σ j m = (IsCMField.complexConj (E N)).toRingEquiv := by
  have h : ∀ n, walk σ j n (generator N) = (generator N)^(a*c^n) := by
    intro n
    induction n with
    | zero => simpa only [walk, pow_zero,mul_one] using hj
    | succ n ih =>
      change σ (walk σ j n (generator N)) = _
      rw [ih,map_pow,hs,←pow_mul,pow_succ]
      congr 1
      ring
  have eq : IsCMField.complexConj (E N) (generator N) = (generator N)⁻¹ := by
    let φ : (E N) →+* ℂ := Classical.choice (inferInstance : Nonempty _)
    apply φ.injective
    rw [map_inv₀, IsCMField.complexEmbedding_complexConj]
    apply (Complex.inv_eq_conj _).symm
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,(generator_primitive N).pow_eq_one,map_one])
      (NeZero.ne N)
  have id : (walk σ j m).toRingHom.toRatAlgHom = (IsCMField.complexConj (E N)).toRingHom.toRatAlgHom := by
    apply ((generator_primitive N).powerBasis ℚ).algHom_ext
    rw [(generator_primitive N).powerBasis_gen ℚ]
    change walk σ j m (generator N) = IsCMField.complexConj (E N) (generator N)
    rw [h,eq,←mul_eq_one_iff_eq_inv₀ ((generator_primitive N).ne_zero (NeZero.ne N)),
      ←pow_succ]
    exact ((generator_primitive N).pow_eq_one_iff_dvd _).mpr neg
  ext t
  exact DFunLike.congr_fun id t

variable [Fact (Odd q)] [NeZero q]

omit [IsCMField (E N)] [NeZero q] in
theorem relative_of_unit {j : (E N) ≃+* (E N)} {x : (E N)ˣ} (good : Admissible q j x) (u : (U N))
    (rep : powerClass q x = powerClass q (asUnit (E N) u)) :
    powerClass q x = relativeClass q j (u^((q+1)/2)) := by
  have inv : powerMap q j.toRingHom (powerClass q x) = (powerClass q x)⁻¹ := by
    change powerClass q (Units.map j.toMonoidHom x) = _
    rw [←map_inv]
    exact congrArg _ (Units.ext (good.1.trans (Units.val_inv_eq_inv_val x).symm))
  have rel : relativeClass q j u = powerClass q x ^ 2 := by
    change powerClass q (asUnit (E N) u / Units.map j.toMonoidHom (asUnit (E N) u)) = _
    rw [_root_.map_div (powerClass q) (asUnit (E N) u) (Units.map j.toMonoidHom (asUnit (E N) u))]
    change powerClass q (asUnit (E N) u) /
      powerMap q j.toRingHom (powerClass q (asUnit (E N) u)) = _
    rw [←rep,inv,div_inv_eq_mul,sq]
  rw [map_pow,rel,←pow_mul,show 2*((q+1)/2)=q+1 by obtain ⟨d,hd⟩ := (Fact.out : Odd q); omega,pow_succ,VariableKernel.classes_exponent]
  exact (one_mul (powerClass q x)).symm

theorem trivial_of_even_unit {j σ : (E N) ≃+* (E N)} {x : (E N)ˣ} {b : ℕ}
    {p a c m : ℕ} [NeZero p] (level : N=p*q) (odd : Odd p)
    (cop : q.Coprime p) (fix : a*p ≡ p [MOD N]) (neg : N∣a*c^m+1)
    (hj : j (generator N) = (generator N)^a)
    (hs : σ (generator N) = (generator N)^c)
    (good : Admissible q j x)
    (wt : powerMap q σ.toRingHom (powerClass q x) = powerClass q x ^ b)
    (even : b^m ≡ 1 [MOD q])
    (unit : ∃ u : (U N), powerClass q x = powerClass q (asUnit (E N) u)) :
    powerClass q x = 1 := by
  obtain ⟨u,hu⟩ := unit
  have hξ : IsPrimitiveRoot ((generator N)^p) q := (generator_primitive N).pow (NeZero.pos _) level
  have hjξ : j ((generator N)^p) = (generator N)^p := by
    rw [map_pow,hj,←pow_mul]
    exact pow_eq_pow_of_modEq fix (generator_primitive N).pow_eq_one
  have real : powerMap q (IsCMField.complexConj (E N)).toRingHom (powerClass q x) =
      powerClass q x := by
    rw [relative_of_unit good u hu]
    let : IsCyclotomicExtension {p*q} ℚ (E N) := by rw [←level]; exact cyclo N
    exact relative_conjugate j hξ hjξ odd cop _
  have action : ∀ n, powerMap q (walk σ j n).toRingHom (powerClass q x) =
      (powerClass q x ^ (b^n))⁻¹ := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero,pow_one,←map_inv]
      change powerClass q (Units.map j.toMonoidHom x) = _
      exact congrArg _ (Units.ext (good.1.trans (Units.val_inv_eq_inv_val x).symm))
    | succ n ih =>
      change powerMap q σ.toRingHom
        (powerMap q (walk σ j n).toRingHom (powerClass q x)) = _
      rw [ih,map_inv,map_pow,wt,←pow_mul,pow_succ']
  have h := action m
  rw [conjugate neg hj hs,pow_eq_pow_of_modEq even (VariableKernel.classes_exponent _),pow_one] at h
  have symm : powerClass q x = (powerClass q x)⁻¹ := real.symm.trans h
  have sqr := eq_inv_iff_mul_eq_one.mp symm
  rw [←sq] at sqr
  have e := VariableKernel.classes_exponent (powerClass q x)
  obtain ⟨d,hd⟩ := (Fact.out : Odd q)
  conv_lhs at e => arg 2; rw [hd]
  rw [pow_succ,pow_mul,sqr,one_pow,one_mul] at e
  exact e


#print axioms relative_of_unit
#print axioms trivial_of_even_unit

end
end Proofs.Beal.VariableOrbitEvenUnit
