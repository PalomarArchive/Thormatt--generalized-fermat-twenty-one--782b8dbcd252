module

public import Proofs.Beal.VariableConductorQuadratic
public import Proofs.Beal.VariableConductorOrbit
import Mathlib.Tactic

/-! # Residue-degree bounds for the two degree-ten models

At eleven the imaginary quadratic discriminant reduces to −1. At two
the real quadratic generator becomes an eleventh root of unity, and
the two models both contain its trace in the residue field.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorPrimeTest
open NumberField Ideal VariableConductorQuadratic VariableConductorOrbit
noncomputable section
set_option maxHeartbeats 1300000

variable {F : Type*} [Field F] [NumberField F]

private theorem no_eleven {k : Type*} [Field k] [Fintype k] (x : k)
    (sq : x^2 = -23) (card : Fintype.card k = 11) : False := by
  have h := FiniteField.cast_card_eq_zero k
  rw [card,Nat.cast_ofNat] at h
  have e : x^2 = -1 := by linear_combination sq - 2*h
  have fixed := FiniteField.pow_card x
  rw [card,show 11 = 2*5+1 by decide,pow_succ,pow_mul,e] at fixed
  have zero : x = 0 := by linear_combination -6*fixed - x*h
  rw [zero] at e
  simp at e

theorem eleven_bound (m : Model F false) {P : Ideal (𝓞 F)} (hP : P.IsMaximal)
    (hd : 11 ∣ P.absNorm) : 121 ≤ P.absNorm := by
  let _ := lies (by decide : Nat.Prime 11) hP hd
  have eq := pow_inertiaDeg 11 P
  by_contra! bad
  have low : P.inertiaDeg ℤ < 2 := by
    by_contra! high
    exact bad.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 11) high).trans_eq eq)
  have card : P.absNorm = 11 := by
    interval_cases P.inertiaDeg ℤ
    · rw [←eq,pow_zero] at hd
      exact False.elim ((by decide : ¬11 ∣ 1) hd)
    · exact eq.symm
  let k := (𝓞 F) ⧸ P
  let _ : Field k := Ideal.Quotient.field P
  let _ : Finite k := (Ideal.absNorm_ne_zero_iff P).mp (by rw [card]; decide)
  let _ : Fintype k := Fintype.ofFinite k
  have h : (2*m.v-1)^2 = -23 := by
    have rel : m.v^2 - 1*m.v + 6 = 0 := m.quadratic
    linear_combination 4*rel
  apply no_eleven (k:=k) (Ideal.Quotient.mk P (2*m.v-1))
  · rw [←map_pow,h,map_neg,map_ofNat]
  · rw [←Nat.card_eq_fintype_card]
    exact (Ideal.absNorm_eq_natCard P).symm.trans card

section Dyadic
open Polynomial

/-- A root of the reciprocal quadratic is primitive, because its
trace satisfies the quintic and the characteristic is two. -/
private theorem primitive {k : Type*} [Field k] [CharP k 2] (w z : k)
    (ht : elevenTracePolynomial w = 0) (hz : z^2-w*z+1 = 0) :
    IsPrimitiveRoot z 11 := by
  have h2 : (2:k) = 0 := by simpa using CharP.cast_eq_zero k 2
  have hn : z ≠ 0 := fun h => by simp [h] at hz
  have he : z+z⁻¹ = w := by field_simp; linear_combination hz
  have ne : z ≠ 1 := by
    intro h
    have h0 : w = 0 := by rw [←he,h,inv_one,one_add_one_eq_two,h2]
    simp [elevenTracePolynomial,h0] at ht
  have id : (z-1)*z^5*elevenTracePolynomial (z+z⁻¹) = z^11-1 := by
    unfold elevenTracePolynomial
    field_simp
    ring
  rw [he,ht,mul_zero] at id
  exact isPrimitiveRoot_of_mem_nthRootsFinset (by decide)
    ((Polynomial.mem_nthRootsFinset (by decide) 1).mpr (sub_eq_zero.mp id.symm)) ne

variable {k : Type*} [Field k] [Fintype k] [CharP k 2] {n : ℕ}

private theorem dyadic_trace (w : k) (ht : elevenTracePolynomial w = 0)
    (card : Fintype.card k = 2^n) : 5 ≤ n := by
  let L := AlgebraicClosure k
  let f := algebraMap k L
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (X^2-C (f w)*X+1 : L[X])
    (by have : (X^2-C (f w)*X+1 : L[X]).degree = 2 := by compute_degree <;> norm_num
        rw [this]; decide)
  have hq : z^2-f w*z+1 = 0 := by simpa [IsRoot] using hz
  have ht' : elevenTracePolynomial (f w) = 0 := by
    simpa [elevenTracePolynomial,map_ofNat] using congrArg f ht
  have hp := primitive (f w) z ht' hq
  have hn := hp.ne_zero (by decide)
  have he : z+z⁻¹ = f w := by field_simp; linear_combination hq
  have hf : z^(2^n)+(z^(2^n))⁻¹ = z+z⁻¹ := by
    rw [←inv_pow,←add_pow_expChar_pow,he,←map_pow,←card,FiniteField.pow_card]
  have fac : (z^(2^n)-z)*(z^(2^n)-z⁻¹) = 0 := by
    field_simp at hf ⊢
    linear_combination hf
  have pos : 1 < 2^n := card ▸ Fintype.one_lt_card
  have dvd : 11 ∣ (2^n-1) ∨ 11 ∣ (2^n+1) := by
    rcases mul_eq_zero.mp fac with h|h
    · left
      apply hp.dvd_of_pow_eq_one
      apply mul_right_cancel₀ hn
      rw [one_mul,←pow_succ,Nat.sub_add_cancel pos.le,sub_eq_zero.mp h]
    · right
      apply hp.dvd_of_pow_eq_one
      rw [pow_succ,sub_eq_zero.mp h,inv_mul_cancel₀ hn]
  by_contra! lt
  have low : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at pos)
  interval_cases n <;> norm_num at dvd

private theorem dyadic_real (w v : k) (ht : elevenTracePolynomial w = 0)
    (hv : v^2-w*v+(6*w^2-23) = 0) (card : Fintype.card k = 2^n) : 10 ≤ n := by
  have h2 : (2:k) = 0 := by simpa using CharP.cast_eq_zero k 2
  have hq : v^2-w*v+1 = 0 := by linear_combination hv + (12-3*w^2)*h2
  have hp := primitive w v ht hq
  have hd := hp.dvd_of_pow_eq_one _
    (FiniteField.pow_card_sub_one_eq_one v (hp.ne_zero (by decide)))
  have pos : 1 < Fintype.card k := Fintype.one_lt_card
  rw [card] at pos hd
  by_contra! lt
  have low : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at pos)
  interval_cases n <;> norm_num at hd

theorem two_bound {e : Bool} (m : Model F e) {P : Ideal (𝓞 F)} (hP : P.IsMaximal)
    (hd : 2 ∣ P.absNorm) : (if e then 1024 else 32) ≤ P.absNorm := by
  let _ := lies (by decide : Nat.Prime 2) hP hd
  have eq := pow_inertiaDeg 2 P
  let K := (𝓞 F) ⧸ P
  let _ : Field K := Ideal.Quotient.field P
  let _ : Finite K := (Ideal.absNorm_ne_zero_iff P).mp (by rw [←eq]; positivity)
  let _ : Fintype K := Fintype.ofFinite K
  have card : Fintype.card K = 2^P.inertiaDeg ℤ := by
    rw [←Nat.card_eq_fintype_card]
    exact (Ideal.absNorm_eq_natCard P).symm.trans eq.symm
  let _ : CharP K 2 := charP_of_card_eq_prime_pow card
  let f := Ideal.Quotient.mk P
  have ht : elevenTracePolynomial (f m.w) = 0 := by
    simpa [elevenTracePolynomial,map_ofNat] using congrArg f m.trace
  rw [←eq]
  cases e
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (dyadic_trace (k:=K) (f m.w) ht card)
  · have hq : (f m.v)^2-f m.w*f m.v+(6*(f m.w)^2-23) = 0 := by
      simpa only [ite_true,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero]
        using congrArg f m.quadratic
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (dyadic_real (k:=K) _ _ ht hq card)

end Dyadic

#print axioms eleven_bound
#print axioms two_bound
end
end Proofs.Beal.VariableConductorPrimeTest
