module

public import Proofs.Beal.VariableConductorQuadratic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Proofs.Beal.ElevenDiscriminantBound
import Mathlib.Tactic

/-! # Discriminant bounds in conductor 253

In each quadratic model the derivative evaluated at the generator
belongs to the relative different. Squaring this value gives either
−23 or 23(4−w²). The norm of 4−w² in the full eleventh cyclotomic
field is 11². The two models have the same relative degree as that
cyclotomic field over the real quintic, so they give the same norm.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorQuadratic
open NumberField Polynomial IntermediateField
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

variable {F : Type*} [Field F] [NumberField F]

/-- A different bound for any quadratic model over the real quintic. -/
private theorem derivative_bound [Algebra ElevenRealField F]
    (b d : 𝓞 ElevenRealField) (v : 𝓞 F)
    (deg : Module.finrank ElevenRealField F = 2)
    (gen : ElevenRealField⟮(v:F)⟯ = ⊤)
    (rel : (v:F)^2 - algebraMap ElevenRealField F (b:ElevenRealField)*(v:F) +
      algebraMap ElevenRealField F (d:ElevenRealField) = 0) :
    (discr F).natAbs ∣ (Algebra.norm ℤ
      (2*v - algebraMap (𝓞 ElevenRealField) (𝓞 F) b)).natAbs * (11^4)^2 := by
  let _ : FiniteDimensional ElevenRealField F :=
    Module.Finite.of_restrictScalars_finite ℚ ElevenRealField _
  have hmin : minpoly ElevenRealField (v:F) =
      X^2 - C (b:ElevenRealField)*X + C (d:ElevenRealField) := by
    have hi := IsIntegral.of_finite ElevenRealField (v:F)
    have hd : (minpoly ElevenRealField (v:F)).natDegree = 2 := by
      rw [←adjoin.finrank hi,gen,finrank_top',deg]
    apply Eq.symm
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) _ (minpoly.dvd _ _ _)
    · rw [hd]
      compute_degree
    · monicity <;> decide
    · rw [map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,aeval_C]
      exact rel
  have hint : minpoly (𝓞 ElevenRealField) v = X^2 - C b*X + C d := by
    apply Polynomial.map_injective (algebraMap (𝓞 ElevenRealField) ElevenRealField)
      (FaithfulSMul.algebraMap_injective _ _)
    rw [←minpoly.isIntegrallyClosed_eq_field_fractions ElevenRealField F
      (Algebra.IsIntegral.isIntegral (R:=𝓞 ElevenRealField) v)]
    change minpoly ElevenRealField (v:F) = _
    rw [hmin]
    simp only [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C]
  have mem : 2*v - algebraMap (𝓞 ElevenRealField) (𝓞 F) b ∈
      differentIdeal (𝓞 ElevenRealField) (𝓞 F) := by
    have generated := congrArg IntermediateField.toSubalgebra gen
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsIntegral.of_finite ElevenRealField (v:F)).isAlgebraic] at generated
    have hd := aeval_derivative_mem_differentIdeal (𝓞 ElevenRealField) ElevenRealField F v generated
    rw [hint] at hd
    simpa only [derivative_add,derivative_sub,derivative_mul,derivative_X_pow,derivative_X,
      derivative_C,zero_mul,zero_add,add_zero,mul_one,map_mul,map_pow,map_sub,aeval_X,aeval_C,
      Nat.cast_ofNat,map_ofNat,Nat.reduceSub,pow_one] using hd
  have eq := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    ElevenRealField (𝓞 ElevenRealField) F (𝓞 F)
  rw [eq,deg]
  apply mul_dvd_mul
  · rw [←Ideal.absNorm_span_singleton]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr mem)
  · exact pow_dvd_pow_of_dvd elevenRealField_natAbs_discr_dvd 2

/-- Factor 4−w² into two primitive-root differences upstairs. -/
theorem trace_norm_sq :
    Algebra.norm ℚ (4-realTraceElement^2)^2 = 11^2 := by
  have norm {x : ElevenCyclotomic} (hx : IsPrimitiveRoot x 11) :
      Algebra.norm ℚ (x - 1) = 11 := by
    simpa using hx.norm_sub_one_of_prime_ne_two'
      (Polynomial.cyclotomic.irreducible_rat (by decide)) (by decide)
  have eq : algebraMap ElevenRealField ElevenCyclotomic (4-realTraceElement^2) =
      (zetaEleven^2-1)*((zetaEleven⁻¹)^2-1) := by
    rw [map_sub,map_pow,map_ofNat]
    change 4-(zetaEleven + zetaEleven⁻¹)^2 = _
    have := zetaEleven_primitive.ne_zero (by decide)
    field_simp
    ring
  have h := congrArg (Algebra.norm ℚ) eq
  rw [←Algebra.norm_norm (S:=ElevenRealField),Algebra.norm_algebraMap,
    Algebra.IsQuadraticExtension.finrank_eq_two,map_pow,map_mul,
    norm (zetaEleven_primitive.pow_of_coprime 2 (by decide)),
    norm (zetaEleven_primitive.inv.pow_of_coprime 2 (by decide)),←sq] at h
  exact h

namespace Model
variable {e : Bool} (m : Model F e)

def delta : 𝓞 F := 2*m.v - (if e then m.w else 1)

theorem delta_sq : m.delta^2 = if e then 23*(4-m.w^2) else -23 := by
  have h := m.quadratic
  cases e <;> simp only [delta,ite_true,ite_false,Bool.false_eq_true] at * <;>
    linear_combination 4*h

theorem trace_norm : Algebra.norm ℚ (4-(m.w:F)^2) = 11^2 := by
  let _ := m.ι.toAlgebra
  let _ : FiniteDimensional ElevenRealField F :=
    Module.Finite.of_restrictScalars_finite ℚ ElevenRealField _
  have eq : 4-(m.w:F)^2 = algebraMap ElevenRealField F (4-realTraceElement^2) := by
    rw [map_sub,map_ofNat,map_pow]
    rfl
  rw [eq,←Algebra.norm_norm (S:=ElevenRealField),Algebra.norm_algebraMap,m.relative_degree,
    map_pow,trace_norm_sq]

theorem delta_norm : (Algebra.norm ℤ m.delta).natAbs = (if e then 11 else 1) * 23^5 := by
  have h : (Algebra.norm ℤ m.delta : ℚ)^2 =
      ((((if e then 11 else 1) * 23^5 : ℕ) : ℚ))^2 := by
    have norm (n : ℚ) : Algebra.norm ℚ (algebraMap ℚ F n) = n^10 := by
      rw [Algebra.norm_algebraMap,m.degree]
    rw [Algebra.coe_norm_int,←map_pow]
    have he : (m.delta:F)^2 = if e then 23*(4-(m.w:F)^2) else -23 := by
      cases e <;> exact congrArg (fun x : 𝓞 F => (x:F)) m.delta_sq
    rw [he]
    cases e
    · simp only [Bool.false_eq_true,ite_false]
      rw [show (-23:F)=algebraMap ℚ F (-23) by simp,norm]
      norm_num
    · simp only [ite_true]
      rw [map_mul,m.trace_norm,show (23:F)=algebraMap ℚ F 23 by simp,norm]
      norm_num
  have hi : Algebra.norm ℤ m.delta ^ 2 = (((if e then 11 else 1) * 23^5 : ℕ):ℤ)^2 := by
    exact_mod_cast h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with hp|hn
  · rw [hp,Int.natAbs_natCast]
  · rw [hn,Int.natAbs_neg,Int.natAbs_natCast]

include m in
theorem discr_dvd : (discr F).natAbs ∣ (if e then 11^9 else 11^8) * 23^5 := by
  let _ := m.ι.toAlgebra
  let b := if e then elevenRealTrace else 1
  let d := if e then 6*elevenRealTrace^2-23 else 6
  have rel : (m.v:F)^2 - algebraMap ElevenRealField F (b:ElevenRealField)*(m.v:F) +
      algebraMap ElevenRealField F (d:ElevenRealField) = 0 := by
    cases e
    · change (m.v:F)^2 - algebraMap ElevenRealField F 1 * (m.v:F) +
        algebraMap ElevenRealField F 6 = 0
      rw [map_one,map_ofNat]
      exact congrArg (fun x : 𝓞 F => (x:F)) m.quadratic
    · change (m.v:F)^2 - algebraMap ElevenRealField F realTraceElement * (m.v:F) +
        algebraMap ElevenRealField F (6*realTraceElement^2-23) = 0
      rw [map_sub,map_mul,map_pow,map_ofNat,map_ofNat]
      exact congrArg (fun x : 𝓞 F => (x:F)) m.quadratic
  have eq : 2*m.v - algebraMap (𝓞 ElevenRealField) (𝓞 F) b = m.delta := by
    cases e
    · change 2*m.v - algebraMap (𝓞 ElevenRealField) (𝓞 F) 1 = _
      rw [map_one]
      rfl
    · rfl
  have hd := derivative_bound b d m.v m.relative_degree m.generate rel
  rw [eq,m.delta_norm] at hd
  rw [show (if e then 11^9 else 11^8)*23^5 =
    (if e then 11 else 1)*23^5*(11^4)^2 by cases e <;> norm_num]
  exact hd

#print axioms trace_norm_sq
#print axioms delta_norm
#print axioms discr_dvd
end Model

end
end Proofs.Beal.VariableConductorQuadratic
