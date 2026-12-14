module

public import Proofs.Beal.VariableConductorQuartic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Proofs.Beal.VariableConductorMinkowski
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # Discriminant bounds in conductor 55

In each quadratic model the derivative evaluated at the generator
belongs to the relative different. Squaring this value gives either
−11 or 11(4−w²). The norm of 4−w² in the full fifth cyclotomic
field is 5². The two models have the same relative degree as that
cyclotomic field over the real quadratic subfield, so they give the same norm.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorQuartic
open NumberField Polynomial IntermediateField
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

variable {F : Type*} [Field F] [NumberField F]

theorem base_discr : (discr Base).natAbs ∣ 5 := by
  have full : (discr Cyclo).natAbs = 5^3 := by
    rw [IsCyclotomicExtension.Rat.discr_prime 5 Cyclo]
    norm_num
  have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    Base (𝓞 Base) Cyclo (𝓞 Cyclo)
  rw [Algebra.IsQuadraticExtension.finrank_eq_two Base Cyclo,full] at h
  have hs : (discr Base).natAbs^2 ∣ 5^3 := h ▸ dvd_mul_left _ _
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow (p:=5) (by decide)).mp
    ((dvd_pow_self (discr Base).natAbs (by decide : 2 ≠ 0)).trans hs)
  rw [hk,←pow_mul] at hs
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 5)).mp hs
  rw [hk]
  exact (Nat.pow_dvd_pow 5 (show k ≤ 1 by omega)).trans (by simp)

/-- A different bound for any quadratic model over the real quadratic subfield. -/
private theorem derivative_bound [Algebra Base F]
    (b d : 𝓞 Base) (v : 𝓞 F)
    (deg : Module.finrank Base F = 2)
    (gen : Base⟮(v:F)⟯ = ⊤)
    (rel : (v:F)^2 - algebraMap Base F (b:Base)*(v:F) +
      algebraMap Base F (d:Base) = 0) :
    (discr F).natAbs ∣ (Algebra.norm ℤ
      (2*v - algebraMap (𝓞 Base) (𝓞 F) b)).natAbs * (5)^2 := by
  let _ : FiniteDimensional Base F :=
    Module.Finite.of_restrictScalars_finite ℚ Base _
  have hmin : minpoly Base (v:F) =
      X^2 - C (b:Base)*X + C (d:Base) := by
    have hi := IsIntegral.of_finite Base (v:F)
    have hd : (minpoly Base (v:F)).natDegree = 2 := by
      rw [←adjoin.finrank hi,gen,finrank_top',deg]
    apply Eq.symm
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) _ (minpoly.dvd _ _ _)
    · rw [hd]
      compute_degree
    · monicity <;> decide
    · rw [map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,aeval_C]
      exact rel
  have hint : minpoly (𝓞 Base) v = X^2 - C b*X + C d := by
    apply Polynomial.map_injective (algebraMap (𝓞 Base) Base)
      (FaithfulSMul.algebraMap_injective _ _)
    rw [←minpoly.isIntegrallyClosed_eq_field_fractions Base F
      (Algebra.IsIntegral.isIntegral (R:=𝓞 Base) v)]
    change minpoly Base (v:F) = _
    rw [hmin]
    simp only [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C]
  have mem : 2*v - algebraMap (𝓞 Base) (𝓞 F) b ∈
      differentIdeal (𝓞 Base) (𝓞 F) := by
    have generated := congrArg IntermediateField.toSubalgebra gen
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsIntegral.of_finite Base (v:F)).isAlgebraic] at generated
    have hd := aeval_derivative_mem_differentIdeal (𝓞 Base) Base F v generated
    rw [hint] at hd
    simpa only [derivative_add,derivative_sub,derivative_mul,derivative_X_pow,derivative_X,
      derivative_C,zero_mul,zero_add,add_zero,mul_one,map_mul,map_pow,map_sub,aeval_X,aeval_C,
      Nat.cast_ofNat,map_ofNat,Nat.reduceSub,pow_one] using hd
  have eq := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    Base (𝓞 Base) F (𝓞 F)
  rw [eq,deg]
  apply mul_dvd_mul
  · rw [←Ideal.absNorm_span_singleton]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr mem)
  · exact pow_dvd_pow_of_dvd base_discr 2

/-- Factor 4−w² into two primitive-root differences upstairs. -/
theorem trace_norm_sq :
    Algebra.norm ℚ (4-t^2)^2 = 5^2 := by
  have norm {x : Cyclo} (hx : IsPrimitiveRoot x 5) :
      Algebra.norm ℚ (x - 1) = 5 := by
    simpa using hx.norm_sub_one_of_prime_ne_two'
      (Polynomial.cyclotomic.irreducible_rat (by decide)) (by decide)
  have eq : algebraMap Base Cyclo (4-t^2) =
      (ζ^2-1)*((ζ⁻¹)^2-1) := by
    rw [map_sub,map_pow,map_ofNat]
    change 4-(ζ + ζ⁻¹)^2 = _
    have := primitive.ne_zero (by decide)
    field_simp
    ring
  have h := congrArg (Algebra.norm ℚ) eq
  rw [←Algebra.norm_norm (S:=Base),Algebra.norm_algebraMap,
    Algebra.IsQuadraticExtension.finrank_eq_two Base Cyclo,map_pow,map_mul,
    norm (primitive.pow_of_coprime 2 (by decide)),
    norm (primitive.inv.pow_of_coprime 2 (by decide)),←sq] at h
  exact h

namespace Model
variable {e : Bool} (m : Model F e)

def delta : 𝓞 F := 2*m.v - (if e then m.w else 1)

theorem delta_sq : m.delta^2 = if e then 11*(4-m.w^2) else -11 := by
  have h := m.quadratic
  cases e <;> simp only [delta,ite_true,ite_false,Bool.false_eq_true] at * <;>
    linear_combination 4*h

theorem trace_norm : Algebra.norm ℚ (4-(m.w:F)^2) = 5^2 := by
  let _ := m.ι.toAlgebra
  let _ : FiniteDimensional Base F :=
    Module.Finite.of_restrictScalars_finite ℚ Base _
  have eq : 4-(m.w:F)^2 = algebraMap Base F (4-t^2) := by
    rw [map_sub,map_ofNat,map_pow]
    rfl
  rw [eq,←Algebra.norm_norm (S:=Base),Algebra.norm_algebraMap,m.relative_degree,
    map_pow,trace_norm_sq]

theorem delta_norm : (Algebra.norm ℤ m.delta).natAbs = (if e then 5 else 1) * 11^2 := by
  have h : (Algebra.norm ℤ m.delta : ℚ)^2 =
      ((((if e then 5 else 1) * 11^2 : ℕ) : ℚ))^2 := by
    have norm (n : ℚ) : Algebra.norm ℚ (algebraMap ℚ F n) = n^4 := by
      rw [Algebra.norm_algebraMap,m.degree]
    rw [Algebra.coe_norm_int,←map_pow]
    have he : (m.delta:F)^2 = if e then 11*(4-(m.w:F)^2) else -11 := by
      cases e <;> exact congrArg (fun x : 𝓞 F => (x:F)) m.delta_sq
    rw [he]
    cases e
    · simp only [Bool.false_eq_true,ite_false]
      rw [show (-11:F)=algebraMap ℚ F (-11) by simp,norm]
      norm_num
    · simp only [ite_true]
      rw [map_mul,m.trace_norm,show (11:F)=algebraMap ℚ F 11 by simp,norm]
      norm_num
  have hi : Algebra.norm ℤ m.delta ^ 2 = (((if e then 5 else 1) * 11^2 : ℕ):ℤ)^2 := by
    exact_mod_cast h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with hp|hn
  · rw [hp,Int.natAbs_natCast]
  · rw [hn,Int.natAbs_neg,Int.natAbs_natCast]

include m in
theorem discr_dvd : (discr F).natAbs ∣ (if e then 5^3 else 5^2) * 11^2 := by
  let _ := m.ι.toAlgebra
  let b := if e then u else 1
  let d := if e then 3*u^2-11 else 3
  have rel : (m.v:F)^2 - algebraMap Base F (b:Base)*(m.v:F) +
      algebraMap Base F (d:Base) = 0 := by
    cases e
    · change (m.v:F)^2 - algebraMap Base F 1 * (m.v:F) +
        algebraMap Base F 3 = 0
      rw [map_one,map_ofNat]
      exact congrArg (fun x : 𝓞 F => (x:F)) m.quadratic
    · change (m.v:F)^2 - algebraMap Base F t * (m.v:F) +
        algebraMap Base F (3*t^2-11) = 0
      rw [map_sub,map_mul,map_pow,map_ofNat,map_ofNat]
      exact congrArg (fun x : 𝓞 F => (x:F)) m.quadratic
  have eq : 2*m.v - algebraMap (𝓞 Base) (𝓞 F) b = m.delta := by
    cases e
    · change 2*m.v - algebraMap (𝓞 Base) (𝓞 F) 1 = _
      rw [map_one]
      rfl
    · rfl
  have hd := derivative_bound b d m.v m.relative_degree m.generate rel
  rw [eq,m.delta_norm] at hd
  rw [show (if e then 5^3 else 5^2)*11^2 =
    (if e then 5 else 1)*11^2*(5)^2 by cases e <;> norm_num]
  exact hd

#print axioms trace_norm_sq
#print axioms delta_norm
#print axioms discr_dvd
end Model

open VariableConductorMinkowski NumberField.InfinitePlace

theorem real_bound [IsTotallyReal F] (m : Model F true) : bound F < 12 := by
  have h := Nat.le_of_dvd (by decide : 0 < 5^3*11^2) m.discr_dvd
  have hs : |(discr F:ℝ)| ≤ (124:ℝ)^2 := by
    rw [←Int.cast_abs,←Int.natCast_natAbs]
    exact_mod_cast (h.trans (by decide : 5^3*11^2 ≤ 124^2))
  have hh := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 124)] at hh
  rw [bound,m.degree,nrComplexPlaces_eq_zero_iff.mpr inferInstance,pow_zero,one_mul]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_lt (by norm_num [Nat.factorial])

theorem imaginary_bound (m : Model F false) : bound F < 9 := by
  have h := Nat.le_of_dvd (by decide : 0 < 5^2*11^2) m.discr_dvd
  have hs : |(discr F:ℝ)| ≤ (55:ℝ)^2 := by
    rw [←Int.cast_abs,←Int.natCast_natAbs]
    exact_mod_cast (h.trans (by decide : 5^2*11^2 ≤ 55^2))
  have hh := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 55)] at hh
  let _ := m.totally_complex
  have nc : nrComplexPlaces F = 2 := by
    have d := IsTotallyComplex.finrank F
    rw [m.degree] at d
    omega
  have hd := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 4/Real.pi)
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_d2.le) 2
  rw [bound,m.degree,nc]
  refine (mul_le_mul hd (mul_le_mul_of_nonneg_left hh (by positivity))
    (by positivity) (by positivity)).trans_lt ?_
  norm_num [Nat.factorial]

#print axioms real_bound
#print axioms imaginary_bound

end
end Proofs.Beal.VariableConductorQuartic
