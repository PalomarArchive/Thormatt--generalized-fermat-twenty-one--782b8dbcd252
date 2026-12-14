module

public import Proofs.Beal.VariableWrap
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # From the conjugate quotient to the rational branches for arbitrary p > q

Lifting Frobenius through the integral power basis gives divisibility
by Φ_p modulo q². The folded coefficient calculation converts this
divisibility to coefficientwise vanishing even when p < 2q.
-/

@[expose] public section
namespace Proofs.Beal.VariableFrobenius
open NumberField Polynomial VariableSlope
noncomputable section
set_option maxHeartbeats 600000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K]
variable {z : K} (hz : IsPrimitiveRoot z p) (h : q < p)

omit [IsCyclotomicExtension {p} ℚ K] in
private theorem minpoly_generator :
    minpoly ℤ hz.toInteger = cyclotomic p ℤ := by
  rw [← minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective (𝓞 K) K)]
  exact (cyclotomic_eq_minpoly hz hp.out.pos).symm

private def sigma (h : q < p) : 𝓞 K →ₐ[ℤ] 𝓞 K :=
  hz.integralPowerBasis.lift (hz.toInteger^q) (by
    rw [hz.integralPowerBasis_gen, minpoly_generator hz, aeval_def,
      eval₂_eq_eval_map, map_cyclotomic]
    exact (hz.toInteger_isPrimitiveRoot.pow_of_coprime q
      ((Nat.coprime_primes hq.out hp.out).mpr h.ne)).isRoot_cyclotomic hp.out.pos)

private theorem sigma_gen : sigma hz h hz.toInteger = hz.toInteger^q := by
  unfold sigma
  exact (congrArg _ hz.integralPowerBasis_gen.symm).trans (PowerBasis.lift_gen ..)

private theorem frobenius_mod (x : 𝓞 K) : (q : 𝓞 K) ∣ x^q - sigma hz h x := by
  let I := Ideal.span {(q : 𝓞 K)}
  let R := 𝓞 K ⧸ I
  let red : 𝓞 K →+* R := Ideal.Quotient.mk I
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change red (x^q - sigma hz h x) = 0
  rcases subsingleton_or_nontrivial R with hs | hs
  · exact Subsingleton.elim _ _
  let : CharP R q := (CharP.charP_iff_prime_eq_zero hq.out).mpr (by
    change (q : R) = 0
    rw [← _root_.map_natCast red q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
  have same : (frobenius R q).comp red = red.comp (sigma hz h).toRingHom := by
    have hgen := hz.integralPowerBasis.algHom_ext
      (f := ((frobenius R q).comp red).toIntAlgHom)
      (g := (red.comp (sigma hz h).toRingHom).toIntAlgHom) (by
        rw [hz.integralPowerBasis_gen]
        change (red hz.toInteger)^q = red (sigma hz h hz.toInteger)
        rw [sigma_gen, map_pow])
    exact congrArg AlgHom.toRingHom hgen
  rw [map_sub, map_pow, sub_eq_zero]
  exact DFunLike.congr_fun same x

include h in
private theorem generator_difference :
    hz.toInteger^q - hz.toInteger ∣ (p : 𝓞 K) := by
  have hq1 : 0 < q-1 := Nat.sub_pos_of_lt hq.out.one_lt
  have hm : (q-1).Coprime p :=
    (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq1 (by omega))).symm
  have hd := (hz.pow_of_coprime (q-1) hm).toInteger_sub_one_dvd_prime'
  have ht : (hz.pow_of_coprime (q-1) hm).toInteger = hz.toInteger^(q-1) := Subtype.ext rfl
  have hu := hz.toInteger_isPrimitiveRoot.isUnit hp.out.ne_zero
  rw [show hz.toInteger^q - hz.toInteger = hz.toInteger * (hz.toInteger^(q-1)-1) by
    rw [mul_sub,mul_one,← pow_succ',Nat.sub_add_cancel hq.out.one_le],hu.mul_left_dvd]
  simpa only [ht] using hd

include h in
private theorem denominator_coprime {a b : ℤ} (hab : IsCoprime a b) :
    IsCoprime (q : 𝓞 K) (b+a*hz.toInteger) := by
  let t := hz.toInteger
  let v : 𝓞 K := b+a*t
  obtain ⟨r,s,hrs⟩ : IsCoprime (a : 𝓞 K) v := hab.intCast.add_mul_left_right t
  obtain ⟨w,hw⟩ := generator_difference hz h
  obtain ⟨k,hk⟩ := frobenius_mod hz h v
  have hs : sigma hz h v = v + a*(t^q-t) := by
    dsimp only [v,t]
    rw [map_add,map_intCast,map_mul,map_intCast,sigma_gen]
    ring
  rw [hs, show v^q = v^(q-1)*v by rw [← pow_succ,Nat.sub_add_cancel hq.out.one_le]] at hk
  change (p : 𝓞 K) = (t^q-t)*w at hw
  have hpq : IsCoprime (q : 𝓞 K) (p : 𝓞 K) := by
    simpa only [Int.cast_natCast] using
      (((Nat.coprime_primes hq.out hp.out).mpr h.ne).isCoprime.intCast (R:=𝓞 K))
  obtain ⟨d,e,hde⟩ := hpq
  change IsCoprime (q : 𝓞 K) v
  refine ⟨d-e*r*w*k,e*(r*w*(v^(q-1)-1)+s*p),?_⟩
  linear_combination hde + e*p*hrs - e*r*a*hw + e*r*w*hk

omit [IsCyclotomicExtension {p} ℚ K] [CharZero K] in
private theorem clear_denominator {u v : 𝓞 K}
    (hy : ∃ y : K, (u : K) / v = y^q) : ∃ w : 𝓞 K, w^q = u*v^(q-1) := by
  obtain ⟨y,hy⟩ := hy
  have eq : (y*(v : K))^q = (u : K)*(v : K)^(q-1) := by
    rw [mul_pow,← hy]
    by_cases hv : (v : K) = 0
    · simp [hv,zero_pow hq.out.ne_zero,zero_pow (Nat.sub_ne_zero_of_lt hq.out.one_lt)]
    rw [show (v : K)^q = v * (v : K)^(q-1) by rw [← pow_succ',Nat.sub_add_cancel hq.out.one_le],
      ← mul_assoc, div_mul_cancel₀ _ hv]
  have hi : IsIntegral ℤ (y*(v : K)) := by
    apply IsIntegral.of_pow hq.out.pos
    rw [eq]
    exact u.isIntegral_coe.mul (v.isIntegral_coe.pow (q-1))
  exact ⟨⟨_,hi⟩,Subtype.ext eq⟩

private theorem integral_cross {u v : 𝓞 K} (hv : IsCoprime (q : 𝓞 K) v)
    (hy : ∃ y : K, (u : K)/v = y^q) :
    (q : 𝓞 K)^2 ∣ u^q * sigma hz h v - v^q * sigma hz h u := by
  obtain ⟨w,hw⟩ := clear_denominator hy
  have h₁ := lift_power (frobenius_mod hz h w)
  rw [← map_pow,hw,map_mul,map_pow,mul_pow] at h₁
  have h₂ := lift_power (frobenius_mod hz h v)
  have cop : IsCoprime ((q : 𝓞 K)^2) ((v^(q-1))^q) := hv.pow_right.pow
  apply cop.dvd_of_dvd_mul_left
  convert dvd_sub (dvd_mul_of_dvd_left h₁ (sigma hz h v))
    (dvd_mul_of_dvd_left h₂ (sigma hz h u)) using 1
  have eq : (v^q)^q = (v^(q-1))^q*v^q := by
    rw [← mul_pow,← pow_succ,Nat.sub_add_cancel hq.out.one_le]
  rw [eq, show sigma hz h v ^ q = sigma hz h v ^ (q-1)*sigma hz h v by
    rw [← pow_succ,Nat.sub_add_cancel hq.out.one_le]]
  ring

omit hq in
private theorem polynomial_dvd {f : ℤ[X]} (hd : (q : 𝓞 K)^2 ∣ aeval hz.toInteger f) :
    cyclotomic p (ZMod (q^2)) ∣ f.map (Int.castRingHom (ZMod (q^2))) := by
  obtain ⟨x,hx⟩ := hd
  obtain ⟨g,hg⟩ := hz.integralPowerBasis.exists_eq_aeval' x
  rw [hz.integralPowerBasis_gen] at hg
  have he : aeval hz.toInteger (f - (q : ℤ[X])^2*g) = 0 := by
    rw [map_sub,map_mul,map_pow,_root_.map_natCast,← hg,hx,sub_self]
  have hdiv := minpoly.isIntegrallyClosed_dvd hz.toInteger.isIntegral he
  rw [minpoly_generator hz] at hdiv
  have red := Polynomial.map_dvd (Int.castRingHom (ZMod (q^2))) hdiv
  have zero : (q : (ZMod (q^2))[X])^2 = 0 := by
    rw [← _root_.map_natCast (C : ZMod (q^2) →+* (ZMod (q^2))[X]) q,
      ← _root_.map_pow,← Nat.cast_pow,ZMod.natCast_self,C_0]
  rwa [map_cyclotomic,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_natCast,zero,zero_mul,sub_zero] at red

include hz h in
/-- A q-th power of the conjugate quotient forces the full cross polynomial
to vanish modulo q² for every pair of odd primes q < p. -/
theorem crossDifference_zero (hl : 2 < q) {a b : ℤ} (hab : IsCoprime a b)
    (hy : ∃ y : K, ((a : K)+b*z)/((b : K)+a*z) = y^q) :
    crossDifference q (a : ZMod (q^2)) b = 0 := by
  let u : 𝓞 K := a+b*hz.toInteger
  let v : 𝓞 K := b+a*hz.toInteger
  have hd := integral_cross hz h (u:=u) (v:=v) (denominator_coprime hz h hab) hy
  let f : ℤ[X] := (C a+C b*X)^q*(C b+C a*X^q) - (C b+C a*X)^q*(C a+C b*X^q)
  have hv : (q : 𝓞 K)^2 ∣ aeval hz.toInteger f := by
    dsimp only [u,v] at hd
    simp only [map_add,map_mul,map_intCast,sigma_gen] at hd
    simpa only [f,map_sub,map_mul,map_add,map_pow,aeval_C,aeval_X,
      algebraMap_int_eq, Int.coe_castRingHom] using hd
  have hr : ∀ t : ℤ, (q : ZMod (q^2)) * (t : ZMod (q^2)) = 0 ↔ (t : ZMod q) = 0 := by
    intro t
    rw [← Int.cast_natCast,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd,
      ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,sq]
    exact mul_dvd_mul_iff_left (by exact_mod_cast hq.out.ne_zero : (q : ℤ) ≠ 0)
  have hu : IsCoprime (a : ZMod q) (b : ZMod q) := hab.intCast
  apply VariableWrap.crossDifference_zero hl h
  · simpa only [ne_eq,hr] using hu.ne_zero_or_ne_zero
  · simpa only [f,crossDifference,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_add,map_C,map_X,Int.coe_castRingHom] using polynomial_dvd hz hv

include hz h in
/-- The rational alternatives from the sum relation and the conjugate quotient. -/
theorem integer_branches (hl : 2 < q) (ht : ScalarTests p q)
    {a b c u : ℤ} {e : ℕ} (hab : IsCoprime a b) (he : e = 0 ∨ e = 1)
    (heq : a^p+b^p = c^q) (hs : a+b = (p : ℤ)^((q-1)*e)*u^q)
    (hy : ∃ y : K, ((a : K)+b*z)/((b : K)+a*z) = y^q) :
    (e = 0 ∧ (q : ℤ)^2 ∣ a*b ∧ ¬ (q : ℤ) ∣ u) ∨
    ((q : ℤ)^2 ∣ a+b ∧ (q : ℤ) ∣ u ∧ ¬ (q : ℤ) ∣ a*b) :=
  VariableSlope.integer_branches hl ht hab he heq hs (crossDifference_zero hz h hl hab hy)

#print axioms crossDifference_zero
#print axioms integer_branches

end
end Proofs.Beal.VariableFrobenius
