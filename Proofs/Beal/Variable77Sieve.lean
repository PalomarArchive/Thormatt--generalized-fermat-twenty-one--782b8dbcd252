module

public import Proofs.Beal.VariableRealFactor
import all Proofs.Beal.VariableRealFactor
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-! # The ramified equal-slope obstruction at 43

The two real primes with traces 4 and −7 give two seventh powers.
Eliminating the cross term gives a diagonal equation over the prime
field with only its zero solution. The argument does not divide by the
sum of the bases, so the same test includes the vanishing sum.
-/

@[expose] public section
namespace Proofs.Beal.Variable77Sieve
open NumberField Polynomial VariableRealFactor
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

private instance : Fact (Nat.Prime 43) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private abbrev k := ZMod 43
private abbrev L := AlgebraicClosure k
private abbrev base := ZMod.castHom (dvd_refl 43) L

private def traceEq (s : k) := s^5+s^4-4*s^3-3*s^2+3*s+1

private theorem root (s : k) (ne : s ≠ 2) (hs : traceEq s = 0) :
    ∃ t : L, IsPrimitiveRoot t 11 ∧ base s = t+t⁻¹ := by
  let P := (X : L[X])^2-C (base s)*X+1
  have dn : P.degree ≠ 0 := by
    have deg : P.natDegree = 2 := by dsimp [P]; compute_degree <;> norm_num
    intro zero
    have dz : P.natDegree = 0 := natDegree_eq_of_degree_eq_some zero
    omega
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root P dn
  change P.eval t = 0 at ht
  simp only [P,eval_add,eval_sub,eval_pow,eval_X,eval_mul,eval_C,eval_one] at ht
  have nt : t ≠ 0 := by rintro rfl; simp at ht
  have trace : base s = t+t⁻¹ := by field_simp; linear_combination -ht
  have h := congrArg base hs
  simp only [traceEq,map_add,map_mul,map_pow,map_sub,map_ofNat,map_zero,map_one,trace] at h
  have period : t^11 = 1 := by
    calc
      t^11 = 1 + (t-1)*t^5*((t+t⁻¹)^5+(t+t⁻¹)^4-4*(t+t⁻¹)^3-
        3*(t+t⁻¹)^2+3*(t+t⁻¹)+1) := by field_simp; ring
      _ = 1 := by rw [h,mul_zero,add_zero]
  refine ⟨t,IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime period ?_),trace⟩
  rintro rfl
  apply ne
  apply base.injective
  rw [trace,map_ofNat]
  norm_num

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
  [IsCyclotomicExtension {11} ℚ K] {z : K} (hz : IsPrimitiveRoot z 11)

set_option backward.isDefEq.respectTransparency false in
private def reduce {t : L} (ht : IsPrimitiveRoot t 11) : 𝓞 K →ₐ[ℤ] L :=
  hz.integralPowerBasis.lift t (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen, ← minpoly.algebraMap_eq
      (show Function.Injective (algebraMap (𝓞 K) K) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ z) = 0
    rw [← show cyclotomic 11 ℤ = minpoly ℤ z from cyclotomic_eq_minpoly hz (by decide),
      aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact ht.isRoot_cyclotomic (by decide))

private theorem inv_power {M : Type*} [Field M] {u : M} (hu : IsPrimitiveRoot u 11) :
    u^10 = u⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ]
  exact hu.pow_eq_one

include hz in
/-- Frobenius is complex conjugation on the specialized integer ring.
This is the real residue-map argument of RealOrbitReduction at 43. -/
private theorem place (s : k) (ne : s ≠ 2) (hs : traceEq s = 0) :
    ∃ φ : O K →+* k, φ (delta hz) = 2-s := by
  obtain ⟨t,ht,trace⟩ := root s ne hs
  let f := reduce hz ht
  have gen : f hz.toInteger = t := by
    rw [← hz.integralPowerBasis_gen]
    exact PowerBasis.lift_gen ..
  let σ := (IsCMField.ringOfIntegersComplexConj K).toRingEquiv.toRingHom.toIntAlgHom
  have conj : IsCMField.ringOfIntegersComplexConj K hz.toInteger = hz.toInteger^10 := by
    apply RingOfIntegers.ext
    change IsCMField.complexConj K z = z^10
    rw [VariableRealFactor.conj_root hz,inv_power hz]
  have inv : t^43 = t⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show 43+1 = 11*4 by decide, pow_mul, ht.pow_eq_one, one_pow]
  have same : (frobenius L 43).toIntAlgHom.comp f = f.comp σ := by
    apply hz.integralPowerBasis.algHom_ext
    rw [hz.integralPowerBasis_gen]
    change (f hz.toInteger)^43 = f (IsCMField.ringOfIntegersComplexConj K hz.toInteger)
    rw [conj,map_pow,gen,inv,inv_power ht]
  let r := f.toRingHom.comp (algebraMap (O K) (𝓞 K))
  have field (v : O K) : r v ∈ base.fieldRange := by
    rw [ZMod.fieldRange_castHom_eq_bot,Subfield.mem_bot_iff_pow_eq_self _ 43]
    have h := DFunLike.congr_fun same (algebraMap (O K) (𝓞 K) v)
    change _ = f (IsCMField.ringOfIntegersComplexConj K (algebraMap (O K) (𝓞 K) v)) at h
    rwa [AlgEquiv.commutes] at h
  let φ := base.rangeRestrictFieldEquiv.symm.toRingHom.comp (r.codRestrict base.fieldRange field)
  refine ⟨φ,base.injective ?_⟩
  have hd : algebraMap (O K) (𝓞 K) (delta hz) = 2-(hz.toInteger+hz.toInteger^10) := by
    apply (FaithfulSMul.algebraMap_injective (𝓞 K) K)
    rw [← IsScalarTower.algebraMap_apply,map_sub,map_ofNat,map_add,map_pow]
    change algebraMap (O K) K (delta hz) = 2-(z+z^10)
    rw [map_delta,inv_power hz]
  have spec : base (φ (delta hz)) = f (algebraMap (O K) (𝓞 K) (delta hz)) :=
    RingHom.rangeRestrictFieldEquiv_apply_symm_apply _ _
  rw [spec, hd, map_sub, map_ofNat, map_add, map_pow, gen, inv_power ht, map_sub, map_ofNat, trace]

private def seventh : Fin 7 → k := ![0,1,6,7,36,37,42]

theorem diagonal (x y z : ZMod 43) (eq : 54*x^7 - 10*y^7 = 11^3*z^7) :
    x^7 = 0 ∧ z^7 = 0 := by
  have cover : ∀ a : k, ∃ i, a^7 = seventh i := by decide +kernel
  have test : ∀ i j l : Fin 7, 54*seventh i - 10*seventh j = 11^3*seventh l →
      seventh i = 0 ∧ seventh l = 0 := by decide +kernel
  obtain ⟨i,hi⟩ := cover x
  obtain ⟨j,hj⟩ := cover y
  obtain ⟨l,hl⟩ := cover z
  rw [hi,hj,hl] at eq
  rw [hi,hl]
  exact test i j l eq

private theorem impossible (a b x y z : k) (cop : IsCoprime a b)
    (hx : 11^4*((a+b)^2+2*(a*b)) = 6*x^7)
    (hy : 11^4*((a+b)^2-9*(a*b)) = -5*y^7)
    (hz : z^7 = 11^2*(a+b)^2) : False := by
  have h : 54*x^7-10*y^7 = 11^3*z^7 := by
    linear_combination -9*hx - 2*hy - 11^3*hz
  obtain ⟨h₁,h₂⟩ := diagonal x y z h
  rw [hz] at h₂
  have hs := (mul_eq_zero.mp h₂).resolve_left (by decide)
  have hsum := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hs
  rw [h₁,hs,zero_add,mul_zero] at hx
  have hab := (mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (by decide))).resolve_left (by decide)
  rcases mul_eq_zero.mp hab with ha | hb
  · simp [ha] at hsum
    exact cop.ne_zero_or_ne_zero.elim (· ha) (· hsum)
  · simp [hb] at hsum
    exact cop.ne_zero_or_ne_zero.elim (· hsum) (· hb)

/-- Exclude the equal-slope ramified branch, including 43 dividing the sum. -/
theorem exclude {a b u : ℤ} (hab : IsCoprime a b) (hs : a+b = (11:ℤ)^6*u^7)
    (power : ∃ y : O K, (11 : O K)^4 * quadratic hz a b = (4 - delta hz) * y^7) : False := by
  obtain ⟨y,hy⟩ := power
  obtain ⟨f,hf⟩ := place hz 4 (by decide) (by decide)
  obtain ⟨g,hg⟩ := place hz (-7) (by decide) (by decide)
  have h₁ := congrArg f hy
  have h₂ := congrArg g hy
  simp only [quadratic,map_sub,map_add,map_mul,map_pow,map_intCast,map_ofNat,hf,hg] at h₁ h₂
  apply impossible (a:k) (b:k) (f y) (g y) ((11*(u:k))^2) hab.intCast
  · linear_combination h₁
  · linear_combination h₂
  · rw [←Int.cast_add,hs,Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_ofNat]
    ring

#print axioms diagonal
#print axioms exclude

end
end Proofs.Beal.Variable77Sieve
