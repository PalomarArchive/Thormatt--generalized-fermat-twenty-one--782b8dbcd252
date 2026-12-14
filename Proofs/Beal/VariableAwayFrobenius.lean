module

public import Proofs.Beal.VariableFrobenius
import all Proofs.Beal.VariableFrobenius
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Frobenius divisibility with no ordering on p and q

The lift only requires distinct primes. The denominator argument uses
the additional fact that p does not divide q−1.
-/

@[expose] public section
namespace Proofs.Beal.VariableAwayFrobenius
open NumberField Polynomial VariableSlope
noncomputable section
set_option maxHeartbeats 600000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K]
variable {z : K} (hz : IsPrimitiveRoot z p) (h : q ≠ p)

def sigma (h : q ≠ p) : 𝓞 K →ₐ[ℤ] 𝓞 K :=
  hz.integralPowerBasis.lift (hz.toInteger^q) (by
    rw [hz.integralPowerBasis_gen, VariableFrobenius.minpoly_generator hz, aeval_def,
      eval₂_eq_eval_map, map_cyclotomic]
    exact (hz.toInteger_isPrimitiveRoot.pow_of_coprime q
      ((Nat.coprime_primes hq.out hp.out).mpr h)).isRoot_cyclotomic hp.out.pos)

theorem sigma_gen : sigma hz h hz.toInteger = hz.toInteger^q := by
  unfold sigma
  exact (congrArg _ hz.integralPowerBasis_gen.symm).trans (PowerBasis.lift_gen ..)

theorem frobenius_mod (x : 𝓞 K) : (q : 𝓞 K) ∣ x^q - sigma hz h x := by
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

private theorem generator_difference (hm : (q-1).Coprime p) :
    hz.toInteger^q - hz.toInteger ∣ (p : 𝓞 K) := by
  have hd := (hz.pow_of_coprime (q-1) hm).toInteger_sub_one_dvd_prime'
  have ht : (hz.pow_of_coprime (q-1) hm).toInteger = hz.toInteger^(q-1) := Subtype.ext rfl
  have hu := hz.toInteger_isPrimitiveRoot.isUnit hp.out.ne_zero
  rw [show hz.toInteger^q - hz.toInteger = hz.toInteger * (hz.toInteger^(q-1)-1) by
    rw [mul_sub,mul_one,← pow_succ',Nat.sub_add_cancel hq.out.one_le],hu.mul_left_dvd]
  simpa only [ht] using hd

include h in
private theorem denominator_coprime (hm : (q-1).Coprime p) {a b : ℤ} (hab : IsCoprime a b) :
    IsCoprime (q : 𝓞 K) (b+a*hz.toInteger) := by
  let t := hz.toInteger
  let v : 𝓞 K := b+a*t
  obtain ⟨r,s,hrs⟩ : IsCoprime (a : 𝓞 K) v := hab.intCast.add_mul_left_right t
  obtain ⟨w,hw⟩ := generator_difference hz hm
  obtain ⟨k,hk⟩ := frobenius_mod hz h v
  have hs : sigma hz h v = v + a*(t^q-t) := by
    dsimp only [v,t]
    rw [map_add,map_intCast,map_mul,map_intCast,sigma_gen]
    ring
  rw [hs, show v^q = v^(q-1)*v by rw [← pow_succ,Nat.sub_add_cancel hq.out.one_le]] at hk
  change (p : 𝓞 K) = (t^q-t)*w at hw
  have hpq : IsCoprime (q : 𝓞 K) (p : 𝓞 K) := by
    simpa only [Int.cast_natCast] using
      (((Nat.coprime_primes hq.out hp.out).mpr h).isCoprime.intCast (R:=𝓞 K))
  obtain ⟨d,e,hde⟩ := hpq
  change IsCoprime (q : 𝓞 K) v
  refine ⟨d-e*r*w*k,e*(r*w*(v^(q-1)-1)+s*p),?_⟩
  linear_combination hde + e*p*hrs - e*r*a*hw + e*r*w*hk

private theorem integral_cross {u v : 𝓞 K} (hv : IsCoprime (q : 𝓞 K) v)
    (hy : ∃ y : K, (u : K)/v = y^q) :
    (q : 𝓞 K)^2 ∣ u^q * sigma hz h v - v^q * sigma hz h u := by
  obtain ⟨w,hw⟩ := VariableFrobenius.clear_denominator hy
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

include hz h in
theorem cross_dvd (hm : (q-1).Coprime p) {a b : ℤ} (hab : IsCoprime a b)
    (hy : ∃ y : K, ((a : K)+b*z)/((b : K)+a*z) = y^q) :
    cyclotomic p (ZMod (q^2)) ∣ crossDifference q (a : ZMod (q^2)) b := by
  let u : 𝓞 K := a+b*hz.toInteger
  let v : 𝓞 K := b+a*hz.toInteger
  have hd := integral_cross hz h (u:=u) (v:=v) (denominator_coprime hz h hm hab) hy
  let f : ℤ[X] := (C a+C b*X)^q*(C b+C a*X^q) - (C b+C a*X)^q*(C a+C b*X^q)
  have hv : (q : 𝓞 K)^2 ∣ aeval hz.toInteger f := by
    dsimp only [u,v] at hd
    simp only [map_add,map_mul,map_intCast,sigma_gen] at hd
    simpa only [f,map_sub,map_mul,map_add,map_pow,aeval_C,aeval_X,
      algebraMap_int_eq, Int.coe_castRingHom] using hd
  simpa only [f,crossDifference,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_add,map_C,map_X,Int.coe_castRingHom] using VariableFrobenius.polynomial_dvd hz hv

#print axioms frobenius_mod
#print axioms cross_dvd

end
end Proofs.Beal.VariableAwayFrobenius
