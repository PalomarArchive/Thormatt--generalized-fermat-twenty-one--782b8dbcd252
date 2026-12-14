module

public import Proofs.Beal.VariableConductorQuartic
import Mathlib.Tactic

/-! # The small residue fields in conductor 55

The trace w satisfies w²+w−1 = 0. Bézout identities with Xⁿ−X
leave four possible residue sizes up to eleven. In the real model
the generator v excludes sizes four and nine.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorFourPrimes
open NumberField Ideal VariableConductorQuartic
noncomputable section
set_option maxHeartbeats 1100000

section Finite
variable {k : Type*} [Field k] [Fintype k] (w v : k)
    (ht : w^2+w-1 = 0) (hv : v^2-w*v+(3*w^2-11) = 0)

include ht in
private theorem small (bound : Fintype.card k ≤ 11) :
    Fintype.card k = 4 ∨ Fintype.card k = 5 ∨ Fintype.card k = 9 ∨ Fintype.card k = 11 := by
  have lo : 1 < Fintype.card k := Fintype.one_lt_card
  have hf := sub_eq_zero.mpr (FiniteField.pow_card w)
  have hc := FiniteField.cast_card_eq_zero k
  have hp := FiniteField.isPrimePow_card k
  interval_cases Fintype.card k
  · exfalso
    apply one_ne_zero (α:=k)
    linear_combination (2*w-1)*ht + (-2*w-3)*hf
  · exfalso
    apply one_ne_zero (α:=k)
    linear_combination (w^2+w-1)*ht + (-w-2)*hf
  · simp
  · simp
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 6) hp)
  · exfalso
    apply one_ne_zero (α:=k)
    rw [Nat.cast_ofNat] at hc
    linear_combination 2*(3*w^6+2*w^5+w^4+w^3+w-4)*ht + 2*(-3*w-5)*hf - hc
  · exfalso
    apply one_ne_zero (α:=k)
    rw [Nat.cast_ofNat] at hc
    linear_combination 5*(22*w^7+13*w^6+9*w^5+4*w^4+5*w^3-w^2+6*w-29)*ht +
      5*(-22*w-35)*hf - 18*hc
  · simp
  · exact False.elim ((by decide +kernel : ¬ IsPrimePow 10) hp)
  · simp

include ht hv in
private theorem no_four (card : Fintype.card k = 4) : False := by
  let _ : CharP k 2 := charP_of_card_eq_prime_pow (show Fintype.card k = 2^2 from card)
  have c : (2:k) = 0 := by simpa using CharP.cast_eq_zero k 2
  have h : v^2 = w*v+w := by linear_combination hv - 3*ht + (w+4)*c
  have h' : w^2 = w+1 := by linear_combination ht - w*c
  have e : v^4 = v+w := by
    rw [show 4=2*2 by decide,pow_mul,h,add_sq,mul_pow,h,h']
    linear_combination (v+1)*ht + (1+w*v*w)*c
  have hc := FiniteField.pow_card v
  rw [card,e] at hc
  have zero : w = 0 := add_eq_left.mp hc
  simp [zero] at ht

include ht hv in
private theorem no_nine (card : Fintype.card k = 9) : False := by
  let _ : CharP k 3 := charP_of_card_eq_prime_pow (show Fintype.card k = 3^2 from card)
  have c : (3:k) = 0 := by simpa using CharP.cast_eq_zero k 3
  have h : v^2-w*v+1 = 0 := by linear_combination hv - (w^2-4)*c
  have nz : v ≠ 0 := fun e => by simp [e] at h
  have trace : v+v⁻¹ = w := by field_simp; linear_combination h
  have id : (v-1)*v^2*((v+v⁻¹)^2+(v+v⁻¹)-1) = v^5-1 := by
    field_simp
    ring
  rw [trace,ht,mul_zero] at id
  have ne : v ≠ 1 := by
    intro e
    rw [←trace,e,inv_one] at ht
    apply one_ne_zero (α:=k)
    linear_combination 2*c - ht
  have hp : IsPrimitiveRoot v 5 :=
    isPrimitiveRoot_of_mem_nthRootsFinset (by decide)
      ((Polynomial.mem_nthRootsFinset (by decide) 1).mpr (sub_eq_zero.mp id.symm)) ne
  have dvd := hp.dvd_of_pow_eq_one _ (FiniteField.pow_card_sub_one_eq_one v nz)
  rw [card] at dvd
  exact (by decide : ¬5 ∣ 9-1) dvd

end Finite

variable {F : Type*} [Field F] [NumberField F] {P : Ideal (𝓞 F)}

theorem real (m : Model F true) (hp : P.IsMaximal) (hn : P ≠ 0) (bd : P.absNorm ≤ 11) :
    P.absNorm = 5 ∨ P.absNorm = 11 := by
  let k := (𝓞 F) ⧸ P
  let _ : Field k := Ideal.Quotient.field P
  let _ : Finite k := (Ideal.absNorm_ne_zero_iff P).mp (mt Ideal.absNorm_eq_zero_iff.mp hn)
  let _ : Fintype k := Fintype.ofFinite k
  let f := Ideal.Quotient.mk P
  have ht : (f m.w)^2+f m.w-1 = 0 := by
    simpa only [map_add,map_sub,map_pow,map_one,map_zero] using congrArg f m.trace
  have hv : (f m.v)^2-f m.w*f m.v+(3*(f m.w)^2-11) = 0 := by
    simpa only [ite_true,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero]
      using congrArg f m.quadratic
  rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card] at bd ⊢
  rcases small (k:=k) _ ht bd with h|h|h|h
  · exact False.elim (no_four (k:=k) _ _ ht hv h)
  · exact Or.inl h
  · exact False.elim (no_nine (k:=k) _ _ ht hv h)
  · exact Or.inr h

theorem imaginary (m : Model F false) (hp : P.IsMaximal) (hn : P ≠ 0) (bd : P.absNorm ≤ 8) :
    P.absNorm = 4 ∨ P.absNorm = 5 := by
  let k := (𝓞 F) ⧸ P
  let _ : Field k := Ideal.Quotient.field P
  let _ : Finite k := (Ideal.absNorm_ne_zero_iff P).mp (mt Ideal.absNorm_eq_zero_iff.mp hn)
  let _ : Fintype k := Fintype.ofFinite k
  let f := Ideal.Quotient.mk P
  have ht : (f m.w)^2+f m.w-1 = 0 := by
    simpa only [map_add,map_sub,map_pow,map_one,map_zero] using congrArg f m.trace
  rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card] at bd ⊢
  rcases small (k:=k) _ ht (bd.trans (by decide)) with h|h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (Nat.not_succ_le_self 8 (h.symm.trans_le bd))
  · exact False.elim ((by decide : ¬11 ≤ 8) (h.symm.trans_le bd))

#print axioms real
#print axioms imaginary

end
end Proofs.Beal.VariableConductorFourPrimes
