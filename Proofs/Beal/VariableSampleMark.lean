module

public import Proofs.Beal.VariableMarks
public import Proofs.Beal.VariableDigit
import Mathlib.Tactic

/-! # Correcting the first digit for a block of q copies

Removing the high coefficients modulo X^q−c cannot change a missing
coefficient. The possible contributions at the high indices are odd
and vanish. The remaining correction is lifted by parity.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp
open Polynomial
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

variable {R K : Type*} [CommRing R] [Field K] {π : R →+* K}
variable {q g n m r : ℕ}
open VariableGaps

private theorem drop_high (q : ℕ) (E : K[X]) (hd : E.natDegree ≤ 2*q) :
    ∃ U : K[X], ∀ j, U.coeff j = E.coeff (j+q) := by
  refine ⟨∑ i ∈ Finset.range (q+1), C (E.coeff (i+q)) * X^i,?_⟩
  intro j
  rw [finsetSum_coeff]
  by_cases h : j ≤ q
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
    · simp
    intro i _ ne
    simp [Ne.symm ne]
  · rw [coeff_eq_zero_of_natDegree_lt (show E.natDegree < j+q by omega)]
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    simp [show j≠i by omega]

private theorem sample_remainder (hg : 2*g+1=q) (E : K[X]) (c : K) (v : ℕ → K)
    (hd : E.natDegree ≤ 2*q) (hi : ∀ i : ℕ, q < i → i%2=1 → E.coeff i=0)
    (hv : ∀ j < g, E.coeff (q-(2*j+1)) = v j) :
    ∃ U F : K[X], F.natDegree ≤ q ∧ (∀ j < g, F.coeff (q-(2*j+1)) = v j) ∧
      F = E + (X^q-C c)*U := by
  obtain ⟨U,hU⟩ := drop_high q E hd
  refine ⟨-U, E-X^q*U+C c*U, ?_, ?_, by ring⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_add,coeff_sub,coeff_X_pow_mul',ite_eq_left (by omega),coeff_C_mul,hU,hU,
      Nat.sub_add_cancel (by omega),coeff_eq_zero_of_natDegree_lt (show E.natDegree < i+q by omega)]
    ring
  intro j hj
  rw [coeff_add,coeff_sub,coeff_X_pow_mul',ite_eq_right (by omega),coeff_C_mul,hU,
    hv j hj,hi _ (by omega) (by omega)]
  ring

private theorem residual_shape (hg : 2*g+1=q) (hgpos : 0 < g)
    (F : K[X]) (c : K) (v : ℕ → K) (hd : F.natDegree ≤ q)
    (hv : ∀ j < g, F.coeff (q-(2*j+1)) = v j) :
    let P := X^(2*g)*F-X^(q+1)*mark g v+C c*(X*mark g v)
    P.natDegree ≤ 2*g+q ∧ Gaps g (2*g+q) P := by
  intro P
  have deg := mark_degree (g:=g) v
  have low : (C c*(X*mark g v)).natDegree ≤ 2*g-1 := by
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    rw [natDegree_X]
    omega
  constructor
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
      · exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
    · omega
  intro j hj
  dsimp only [P]
  have hl : (C c*(X*mark g v)).coeff (2*g+q-(2*j+1)) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_add,hl,coeff_sub,coeff_X_pow_mul',ite_eq_left (by omega),
      coeff_X_pow_mul',ite_eq_left (by omega),
      show 2*g+q-(2*j+1)-2*g=q-(2*j+1) by omega,
      show 2*g+q-(2*j+1)-(q+1)=2*(g-1-j) by omega,mark_coeff _ hj,hv j hj]
  ring

private theorem parity_fit {s a : ℕ} {F : K[X]}
    (par : (s+a)%2 = n%2) (hf : ∀ i, F.coeff i ≠ 0 → 2*i+s+a ≤ n) :
    Fits n a (X^s * F.comp (X^2)) := by
  intro i hi
  rw [← expand_eq_comp_X_pow, coeff_X_pow_mul', coeff_expand (by decide : 0 < 2)] at hi
  split_ifs at hi with hs he
  · have := hf _ hi
    omega
  · exact (hi rfl).elim
  · exact (hi rfl).elim

theorem lift_gaps (hg : 2*g+1=q) (surj : Function.Surjective π)
    {P : K[X]} (hn : 2*g ≤ n) (hd : P.natDegree ≤ n) (gap : Gaps g n P) :
    ∃ A B : R[X], Shape q n A B ∧ P = red π A + red π B := by
  obtain ⟨U,V,h,hU,hV⟩ := split_parity hn hd gap
  have hF : Fits n 0 (X^(n%2)*U.comp (X^2)) := parity_fit (by omega) hU
  have hG : Fits n q (X^(1-n%2)*V.comp (X^2)) := parity_fit (by omega) (by rwa [← hg])
  obtain ⟨A,hA,rA⟩ := hF.lift_coeffs surj
  obtain ⟨B,hB,rB⟩ := hG.lift_coeffs surj
  exact ⟨A,B,⟨hA,hB⟩,by rw [rA,rB,h]⟩

theorem adjust_sample (hg : 2*g+1=q) (hgpos : 0<g) (surj : Function.Surjective π)
    (E : K[X]) (c : K) (v : ℕ → K)
    (hd : E.natDegree ≤ 2*q) (hi : ∀ i : ℕ, q < i → i%2=1 → E.coeff i=0)
    (hv : ∀ j < g, E.coeff (q-(2*j+1)) = v j) :
    ∃ A B U : R[X], Shape q (2*g+q) A B ∧
      X^(q-2)*(X^(2*g)*E + X^(2*g)*(X^q-C c)*red π U - red π A - red π B)
        = X^(2*g)*(X^q-C c)*mark g v := by
  obtain ⟨u,F,df,hf,e⟩ := sample_remainder hg E c v hd hi hv
  obtain ⟨d,l⟩ := residual_shape hg hgpos F c v df hf
  obtain ⟨A,B,s,k⟩ := lift_gaps hg surj (by omega) d l
  obtain ⟨U,hU⟩ := Polynomial.map_surjective π surj u
  refine ⟨A,B,U,s,?_⟩
  rw [show red π U = u from hU, sub_sub, ← k,e,pow_succ _ q]
  have t : (X:K[X])^(q-2)*X = X^(2*g) := by rw [← pow_succ,show q-2+1=2*g by omega]
  linear_combination (X^q-C c)*mark g v*t

/-- The first obstruction of q copies in the cusp parameter. -/
def coordinate (q g : ℕ) (x t : K) (j : ℕ) : K :=
  (t^(2*j+1)-(-x)^(g-j)*t^q)/↑(2*j+1)

theorem sample [IsDomain R] [CharZero R] [Fact q.Prime] [CharP K q]
    (hg : 2*g+1=q) (hgpos : 0<g) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) {x d : R} (hd : (q:R) ∣ x^q+d) (t : R) :
    Marked π q ((1+C x*X^2)^q+C d*X^(2*q)) (X^(2*g)*(X-C t)^q)
      (2*g+q) 1 (-mark g (coordinate q g (π x) (π t))) := by
  intro S hs
  obtain ⟨E,he,deg,hi,hv⟩ := sample_digit ker hg hd t hs
  obtain ⟨A,B,U,shape,h⟩ := adjust_sample hg hgpos surj (red π E) ((π t)^q)
    (fun j => -coordinate q g (π x) (π t) j) deg hi (by simpa only [coordinate,neg_div] using hv)
  rw [mark_neg] at h
  refine adjust (P:=X^(2*g+q)) (Q:=C (-t^q)*X^(2*g)) (E:=X^(2*g)*E)
    (U:=U) (CharP.cast_eq_zero K q) (by decide) hs
    ⟨fits_pow _,fits_term _ _ _ _ (by omega) (by omega)⟩ ?_ shape ?_
  · rw [he,pow_one,pow_add,map_neg,map_pow]
    ring
  · simp only [map_mul,map_pow,red_X_sub,red_X,sub_pow_char]
    rw [map_pow] at h
    exact h

#print axioms sample
#print axioms adjust_sample
end
end Proofs.Beal.VariableCusp
