module

public import Proofs.Beal.VariableDigit
public import Proofs.Beal.VariableCharacter
import Mathlib.Tactic

/-! # The odd part of the first digit

Specialize the translated cusp to x=d=0. Evaluating the resulting
error at 1 and −1 keeps exactly the coefficients already computed
for the moving points. No new binomial congruence is needed.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp
open Polynomial
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

variable {R K : Type*} [CommRing R] [Field K] {π : R →+* K}
variable {q g n m r : ℕ}
open Finset VariableCharacter

private theorem pair_sum (v : ℕ → K) (g : ℕ) :
    (∑ i ∈ range (2*g), (v i + v i*(-1:K)^i)) = 2*∑ j ∈ range g, v (2*j) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, pow_succ, pow_mul,
      neg_one_sq,one_pow,sum_range_succ]
    ring

private theorem even_coefficients (hg : 2*g+1=q) {E : K[X]}
    (hd : E.natDegree ≤ q) (h0 : E.coeff 0 = 0) :
    E.eval 1 + E.eval (-1) = 2*∑ j ∈ range g, E.coeff (q-(2*j+1)) := by
  have h : E.natDegree < 2*(g+1) := by omega
  rw [eval_eq_sum_range' h,eval_eq_sum_range' h,← sum_add_distrib]
  simp only [one_pow,mul_one]
  rw [pair_sum E.coeff (g+1),sum_range_succ',Nat.mul_zero,h0,add_zero,
    ← sum_range_reflect (fun i => E.coeff (2*(i+1))) g]
  congr 1
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  congr 1
  omega

theorem odd_binomial [IsDomain R] [CharZero R] [Fact q.Prime] [CharP K q]
    (hg : 2*g+1=q) (ker : ∀ r, π r=0 ↔ (q:R) ∣ r) (t : R) :
    ∃ b : R, (1-t)^q-(1+t)^q+2*t^q = q*b ∧
      π b = -2*∑ j ∈ range (q/2), (π t)^(2*j+1)/↑(2*j+1) := by
  have hq : Odd q := ⟨g,hg.symm⟩
  have h0 : (q:R) ∣ (0:R)^q+0 := by simp [zero_pow hq.pos.ne']
  have root : Root q ((1+C (0:R)*X^2)^q+C 0*X^(2*q)) 1 2 := by
    constructor <;> simp
  obtain ⟨E,eq,_,_,gap⟩ := sample_digit ker hg h0 t root
  have e (x : R) : (x-t)^q = x^q-t^q+q*(E.eval x) := by
    simpa using congrArg (eval x) eq
  have nq : (q:R) ≠ 0 := Nat.cast_ne_zero.mpr hq.pos.ne'
  have E0 : E.coeff 0 = 0 := by
    apply mul_left_cancel₀ nq
    rw [mul_zero,coeff_zero_eq_eval_zero]
    have u := e 0
    rw [zero_sub,hq.neg_pow,zero_pow hq.pos.ne'] at u
    linear_combination -u
  have ed : (red π E).natDegree ≤ q := by
    apply natDegree_map_le.trans
    rw [← natDegree_C_mul (p:=E) nq,map_natCast,
      show (q:R[X])*E=(X-C t)^q-(X^q-C (t^q)*1) by linear_combination -eq]
    apply (natDegree_sub_le ..).trans
    rw [natDegree_pow,natDegree_X_sub_C,mul_one,mul_one]
    exact max_le le_rfl ((natDegree_sub_le ..).trans (by simp))
  refine ⟨E.eval 1 + E.eval (-1), ?_, ?_⟩
  · have em := e (-1)
    rw [show (-1:R)-t= -(1+t) by ring,hq.neg_pow,hq.neg_pow] at em
    linear_combination e 1 + em
  · have z : (red π E).coeff 0 = 0 := by simp [red,E0]
    have u (x : R) : π (E.eval x) = (red π E).eval (π x) := by
      change _ = (E.map π).eval _
      rw [eval_map_apply]
    rw [map_add,u,u,map_neg,map_one,even_coefficients hg ed z,show q/2=g by omega,
      neg_mul,← mul_neg,← Finset.sum_neg_distrib]
    congr 1
    refine sum_congr rfl ?_
    intro j hj
    have h := mem_range.mp hj
    rw [gap j h,map_zero,neg_zero,zero_pow (by omega : g-j ≠ 0),zero_mul,sub_zero,neg_div]

#print axioms odd_binomial
end
end Proofs.Beal.VariableCusp
