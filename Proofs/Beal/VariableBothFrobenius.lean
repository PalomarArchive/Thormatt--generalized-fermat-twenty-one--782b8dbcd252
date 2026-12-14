module

public import Proofs.Beal.VariableAwayFrobenius
import all Proofs.Beal.VariableFrobenius
import Mathlib.Tactic

/-! # Two denominator clearings in the Frobenius calculation

Clear the two reciprocal q-th powers separately. Modulo q² the two
coordinates generate the unit ideal, since their span contains ζ²−1
and hence p. Their powers therefore also generate the unit ideal.
This argument includes the case q ≡ 1 modulo p.
-/

@[expose] public section
namespace Proofs.Beal.VariableBothFrobenius

open NumberField Polynomial VariableSlope VariableAwayFrobenius
noncomputable section
set_option maxHeartbeats 850000

/-- Cancel a pair of powers which together are unimodular modulo d. -/
theorem cancel_pair {R : Type*} [CommRing R] {d r s u v x : R} {n : ℕ}
    (h : IsCoprime d (r*u+s*v)) (hu : d ∣ u^n*x) (hv : d ∣ v^n*x) :
    d ∣ x := by
  let I := Ideal.span {d}
  let f := Ideal.Quotient.mk I
  have ker (y : R) : f y = 0 ↔ d ∣ y :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have cop : IsCoprime (f u) (f v) := by
    obtain ⟨a,b,e⟩ := h
    have b' := congrArg f e
    rw [map_add,map_mul,(ker d).mpr dvd_rfl,mul_zero,zero_add,map_mul,map_add,
      map_mul,map_mul,map_one,mul_add,←mul_assoc,←mul_assoc] at b'
    exact ⟨_,_,b'⟩
  obtain ⟨a,b,e⟩ : IsCoprime (f u ^ n) (f v ^ n) := cop.pow
  have U := (ker _).mpr hu
  have V := (ker _).mpr hv
  rw [map_mul,map_pow] at U V
  apply (ker _).mp
  rw [←one_mul (f x),←e,add_mul,mul_assoc,mul_assoc,U,V,mul_zero,mul_zero,add_zero]

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z p) (h : q ≠ p)

/-- The original denominator clearing, before any cancellation. -/
private theorem cleared {u v : 𝓞 K} (hy : ∃ y : K, (u : K)/v = y^q) :
    (q : 𝓞 K)^2 ∣ v^((q-1)*q) * (u^q * sigma hz h v - v^q * sigma hz h u) := by
  obtain ⟨w,hw⟩ := VariableFrobenius.clear_denominator hy
  have h₁ := lift_power (frobenius_mod hz h w)
  rw [← map_pow,hw,map_mul,map_pow,mul_pow] at h₁
  have h₂ := lift_power (frobenius_mod hz h v)
  convert dvd_sub (dvd_mul_of_dvd_left h₁ (sigma hz h v))
    (dvd_mul_of_dvd_left h₂ (sigma hz h u)) using 1
  have eq : (v^q)^q = (v^(q-1))^q*v^q := by
    rw [← mul_pow,← pow_succ,Nat.sub_add_cancel hq.out.one_le]
  rw [pow_mul,eq, show sigma hz h v ^ q = sigma hz h v ^ (q-1)*sigma hz h v by
    rw [← pow_succ,Nat.sub_add_cancel hq.out.one_le]]
  ring

include hz h in
/-- The cross polynomial is divisible by Φₚ for distinct primes,
provided p is odd. Neither residue order nor prime size enters. -/
theorem cross_dvd (hp' : 2 < p) {a b : ℤ} (hab : IsCoprime a b)
    (hy : ∃ y : K, ((a : K)+b*z)/((b : K)+a*z) = y^q) :
    cyclotomic p (ZMod (q^2)) ∣ crossDifference q (a : ZMod (q^2)) b := by
  let t := hz.toInteger
  let u : 𝓞 K := a+b*t
  let v : 𝓞 K := b+a*t
  have huv : ∃ y : K, (u : K)/v = y^q := hy
  have hvu : ∃ y : K, (v : K)/u = y^q := by
    obtain ⟨y,e⟩ := huv
    exact ⟨y⁻¹,by rw [inv_pow,←e,inv_div]⟩
  have hv := cleared hz h huv
  have hu := cleared hz h hvu
  rw [← neg_sub, mul_neg,dvd_neg] at hu
  obtain ⟨r,s,hrs⟩ := hab.intCast (R:=𝓞 K)
  have eq : (s*t-r)*u + (r*t-s)*v = t^2-1 := by
    dsimp only [u,v]
    linear_combination (t^2-1)*hrs
  have hpq : IsCoprime (q : 𝓞 K) (p : 𝓞 K) := by
    simpa only [Int.cast_natCast] using
      (((Nat.coprime_primes hq.out hp.out).mpr h).isCoprime.intCast (R:=𝓞 K))
  have htwo := hz.pow_of_coprime 2 ((Nat.coprime_primes Nat.prime_two hp.out).mpr hp'.ne)
  have hpdiv : t^2 - 1 ∣ (p:𝓞 K) := by
    have ht : htwo.toInteger = t^2 := Subtype.ext rfl
    rw [←ht]
    exact htwo.toInteger_sub_one_dvd_prime'
  have cop : IsCoprime ((q:𝓞 K)^2) ((s*t-r)*u + (r*t-s)*v) := by
    rw [eq]
    exact (hpq.of_isCoprime_of_dvd_right hpdiv).pow_left
  have hd := cancel_pair cop hu hv
  let f : ℤ[X] := (C a+C b*X)^q*(C b+C a*X^q) - (C b+C a*X)^q*(C a+C b*X^q)
  have hf : (q : 𝓞 K)^2 ∣ aeval hz.toInteger f := by
    dsimp only [u,v,t] at hd
    simp only [map_add,map_mul,map_intCast,sigma_gen] at hd
    simpa only [f,map_sub,map_mul,map_add,map_pow,aeval_C,aeval_X,
      algebraMap_int_eq,Int.coe_castRingHom] using hd
  simpa only [f,crossDifference,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_add,map_C,map_X,Int.coe_castRingHom] using VariableFrobenius.polynomial_dvd hz hf

#print axioms cancel_pair
#print axioms cross_dvd

end
end Proofs.Beal.VariableBothFrobenius
