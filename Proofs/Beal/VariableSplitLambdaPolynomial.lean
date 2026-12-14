module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic

/-! # Factoring a prime by rotation differences

The product of geometric sums takes the value (q−1)! at 1. Subtract
a multiple of Φ_q to make this value exactly −1 by Wilson's theorem.
This normalization makes sense before passing to any torsion quotient.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitLambdaPolynomial
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 800000

def factors (q : ℕ) : ℤ[X] :=
  ∏ j ∈ range (q-1), ∑ i ∈ range (j+1), X^i

theorem at_one (q : ℕ) : (factors q).eval 1 = ((q-1).factorial : ℤ) := by
  simp only [factors,eval_prod,eval_finsetSum,eval_pow,eval_X,one_pow,
    sum_const,card_range,nsmul_eq_mul,mul_one,←Nat.cast_prod,prod_range_add_one_eq_factorial]

theorem at_root {q : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z q) (hq : 0 < q) :
    (1-z)^(q-1) * aeval z (factors q) = (q:ℂ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hp : (1-z)^n = ∏ _ ∈ range n, (1-z) := by rw [prod_const,card_range]
  simp only [Nat.succ_sub_one,factors,map_prod,map_sum,map_pow,aeval_X,hp,
    ←prod_mul_distrib,mul_neg_geom_sum,hz.prod_one_sub_pow_eq_order,Nat.cast_succ]

variable (q : ℕ) [Fact q.Prime]

theorem normalized : ∃ F : ℤ[X], F.eval 1 = -1 ∧
    ∀ z : ℂ, IsPrimitiveRoot z q → (1-z)^(q-1) * aeval z F = (q:ℂ) := by
  have hq : Nat.Prime q := Fact.out
  have h : q ∣ (q-1).factorial+1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,ZMod.wilsons_lemma,neg_add_cancel]
  obtain ⟨a,ha⟩ := h
  refine ⟨factors q - cyclotomic q ℤ * C (a:ℤ),?_,?_⟩
  · rw [eval_sub,eval_mul,at_one,eval_one_cyclotomic_prime,eval_C]
    have hz := congrArg (Nat.cast : ℕ → ℤ) ha
    push_cast at hz
    omega
  · intro z hz
    rw [map_sub,map_mul,cyclotomic_eq_minpoly hz hq.pos,minpoly.aeval,zero_mul,sub_zero]
    exact at_root hz hq.pos

theorem factor (m : ℕ) : ∃ H : ℤ[X],
    cyclotomic q ℤ ∣ (1-X)^((q-1)*m) * (C ((-1:ℤ)^m) + (X-1)*H) - (↑(q^m : ℕ) : ℤ[X]) := by
  obtain ⟨F,hF,hz⟩ := normalized q
  obtain ⟨H,hH⟩ := X_sub_C_dvd_sub_C_eval (a:=(1:ℤ)) (p:=F^m)
  rw [eval_pow,hF,C_1,sub_eq_iff_eq_add',eq_comm] at hH
  have hq : Nat.Prime q := Fact.out
  have h := Complex.isPrimitiveRoot_exp q hq.ne_zero
  refine ⟨H,?_⟩
  rw [hH,cyclotomic_eq_minpoly h hq.pos]
  apply minpoly.isIntegrallyClosed_dvd (h.isIntegral hq.pos)
  rw [map_sub,map_mul,map_pow,map_pow,map_sub,map_one,aeval_X,map_natCast,
    pow_mul,←mul_pow,hz _ h,Nat.cast_pow,sub_self]

#print axioms normalized
#print axioms factor
end
end Proofs.Beal.VariableSplitLambdaPolynomial
