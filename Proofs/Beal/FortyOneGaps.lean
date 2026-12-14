module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

/-! # The three missing powers at the septic cusp

For a monic polynomial D of degree n with gaps at n−1, n−3 and n−5,
three linear forms read off the coefficients of T⁻¹, T⁻³ and T⁻⁵ in
P/D when P has degree at most n. For P = D/(T−a) they give 1, a²
and a⁴. In characteristic seven the three positions 1, 2, 3 therefore
allow arbitrary simultaneous corrections.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneGaps

open Polynomial
noncomputable section

variable {k : Type*} [Field k]

def Gaps (n : ℕ) (P : k[X]) : Prop :=
  P.coeff (n-1) = 0 ∧ P.coeff (n-3) = 0 ∧ P.coeff (n-5) = 0

def first (n : ℕ) : k[X] →ₗ[k] k := lcoeff k (n-1)

def third (n : ℕ) (D : k[X]) : k[X] →ₗ[k] k :=
  lcoeff k (n-3) - D.coeff (n-2) • first n

def fifth (n : ℕ) (D : k[X]) : k[X] →ₗ[k] k :=
  lcoeff k (n-5) - D.coeff (n-2) • third n D - D.coeff (n-4) • first n

theorem first_apply (n : ℕ) (P : k[X]) : first n P = P.coeff (n-1) := rfl

theorem third_apply (n : ℕ) (D P : k[X]) :
    third n D P = P.coeff (n-3) - D.coeff (n-2) * first n P := rfl

theorem fifth_apply (n : ℕ) (D P : k[X]) :
    fifth n D P = P.coeff (n-5) - D.coeff (n-2) * third n D P -
      D.coeff (n-4) * first n P := rfl

/-- Vanishing of the corrected coefficients is equivalent to missing
the three highest opposite-parity powers. -/
theorem gaps_iff (n : ℕ) (D P : k[X]) :
    Gaps n P ↔ first n P = 0 ∧ third n D P = 0 ∧ fifth n D P = 0 := by
  simp +contextual [Gaps, fifth_apply, third_apply, first_apply]

variable {n : ℕ} {D D₁ D₂ D₃ Q : k[X]} {a : k}

theorem quotient_degree (hD : D.Monic) (hd : D.natDegree = n)
    (hq : D = (X-C a)*Q) : Q.natDegree < n := by
  have nq : Q ≠ 0 := by rintro rfl; exact hD.ne_zero (by simpa using hq)
  rw [hq, natDegree_mul (X_sub_C_ne_zero a) nq, natDegree_X_sub_C] at hd
  omega

/-- The three coefficients of the simple pole at a. -/
theorem quotient_coeffs (hn : 6 ≤ n) (hD : D.Monic) (hd : D.natDegree = n)
    (hg : Gaps n D) (hq : D = (X-C a)*Q) :
    first n Q = 1 ∧ third n D Q = a^2 ∧ fifth n D Q = a^4 := by
  have rec' (m : ℕ) : Q.coeff m = D.coeff (m+1) + a * Q.coeff (m+1) := by
    rw [hq, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, sub_add_cancel]
  have step (i : ℕ) (hi : i < n) :
      Q.coeff (n-(i+1)) = D.coeff (n-i) + a * Q.coeff (n-i) := by
    rw [rec', show n-(i+1)+1 = n-i by omega]
  have leading : D.coeff n = 1 := hd ▸ hD.coeff_natDegree
  have q0 := coeff_eq_zero_of_natDegree_lt (quotient_degree hD hd hq)
  have h1 : first n Q = 1 := by
    rw [first_apply, step 0 (by omega), Nat.sub_zero, leading, q0, mul_zero, add_zero]
  have h2 : Q.coeff (n-2) = a := by
    rw [step 1 (by omega), hg.1, ← first_apply, h1, mul_one, zero_add]
  have h3 : third n D Q = a^2 := by
    rw [third_apply, step 2 (by omega), h2, h1]
    ring
  refine ⟨h1,h3,?_⟩
  rw [fifth_apply, h3, h1, step 4 (by omega), step 3 (by omega), hg.2.1,
    step 2 (by omega), h2]
  ring

/-- A weighted sum of simple poles has zero gaps precisely when its
zeroth, second and fourth moments vanish. -/
theorem sum_quotients_iff (hn : 6 ≤ n) (hD : D.Monic) (hd : D.natDegree = n)
    (hg : Gaps n D) {ι : Type*} (s : Finset ι) (c a : ι → k) (q : ι → k[X])
    (hq : ∀ i ∈ s, D = (X-C (a i)) * q i) :
    Gaps n (∑ i ∈ s, C (c i) * q i) ↔
      (∑ i ∈ s, c i) = 0 ∧ (∑ i ∈ s, c i * a i ^ 2) = 0 ∧
      (∑ i ∈ s, c i * a i ^ 4) = 0 := by
  have vals i hi := quotient_coeffs hn hD hd hg (hq i hi)
  rw [gaps_iff n D]
  simp only [← smul_eq_C_mul, map_sum, map_smul, smul_eq_mul]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [Finset.sum_congr rfl (fun i hi => show c i * first n (q i) = c i by
      rw [(vals i hi).1, mul_one])]
  · rw [Finset.sum_congr rfl (fun i hi => congrArg (c i * ·) (vals i hi).2.1)]
  · rw [Finset.sum_congr rfl (fun i hi => congrArg (c i * ·) (vals i hi).2.2)]

/-- Support formulation, including the endpoint n = 6, where no term
of the opposite parity can occur. -/
theorem support_iff (hn : 6 ≤ n) (P : k[X]) :
    P.natDegree ≤ n ∧ Gaps n P ↔
      ∀ i : ℕ, P.coeff i ≠ 0 → i ≤ n ∧ (i % 2 ≠ n % 2 → i + 7 ≤ n) := by
  constructor
  · rintro ⟨hd, h₁, h₃, h₅⟩ i hi
    have bound : i ≤ n :=
      le_of_not_gt fun h => hi (coeff_eq_zero_of_natDegree_lt (hd.trans_lt h))
    have h1 : i ≠ n-1 := fun he => hi (he.symm ▸ h₁)
    have h3 : i ≠ n-3 := fun he => hi (he.symm ▸ h₃)
    have h5 : i ≠ n-5 := fun he => hi (he.symm ▸ h₅)
    exact ⟨bound, by omega⟩
  · intro h
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi =>
      by_contra fun nz => hi.not_ge (h i nz).1, ?_⟩
    unfold Gaps
    refine ⟨?_,?_,?_⟩ <;> by_contra nz <;> have := h _ nz <;> omega

private theorem parity_identity (P : k[X]) :
    P = (contract 2 P).comp (X^2) + X * (contract 2 P.divX).comp (X^2) := by
  rw [← expand_eq_comp_X_pow, ← expand_eq_comp_X_pow]
  ext i
  rw [coeff_add]
  rcases i with _ | i
  · simp [coeff_expand, coeff_contract]
  rw [coeff_X_mul, coeff_expand (by decide : 0 < 2), coeff_expand (by decide : 0 < 2),
    coeff_contract (by decide : 2 ≠ 0), coeff_contract (by decide : 2 ≠ 0), coeff_divX]
  by_cases hi : 2 ∣ i
  · rw [ite_eq_right (by omega : ¬2 ∣ i+1), ite_eq_left hi, zero_add,
      show i/2*2 = i by omega]
  · rw [ite_eq_left (by omega : 2 ∣ i+1), ite_eq_right hi, add_zero,
      show (i+1)/2*2 = i+1 by omega]

/-- Split the allowed terms by parity. The support bounds are expressed
before doubling the exponents, with the parity shift made explicit. -/
theorem split_parity (hn : 6 ≤ n) {P : k[X]} (hd : P.natDegree ≤ n) (hg : Gaps n P) :
    ∃ A B : k[X],
      P = X^(n%2)*A.comp (X^2) + X^(1-n%2)*B.comp (X^2) ∧
      (∀ i, A.coeff i ≠ 0 → 2*i + n%2 ≤ n) ∧
      (∀ i, B.coeff i ≠ 0 → 2*i + (1-n%2) + 7 ≤ n) := by
  have supp := (support_iff hn P).mp ⟨hd,hg⟩
  rcases (by omega : n%2 = 0 ∨ n%2 = 1) with he|ho
  · refine ⟨contract 2 P, contract 2 P.divX, ?_, ?_, ?_⟩
    · simpa only [he, Nat.sub_zero, pow_zero, pow_one, one_mul] using parity_identity P
    · intro i hi
      rw [coeff_contract (by decide : 2 ≠ 0)] at hi
      have := supp _ hi
      omega
    · intro i hi
      rw [coeff_contract (by decide : 2 ≠ 0), coeff_divX] at hi
      have := supp _ hi
      omega
  · refine ⟨contract 2 P.divX, contract 2 P, ?_, ?_, ?_⟩
    · simpa only [ho, Nat.sub_self, pow_zero, pow_one, one_mul, add_comm] using parity_identity P
    · intro i hi
      rw [coeff_contract (by decide : 2 ≠ 0), coeff_divX] at hi
      have := supp _ hi
      omega
    · intro i hi
      rw [coeff_contract (by decide : 2 ≠ 0)] at hi
      have := supp _ hi
      omega

section Seven
variable [CharP k 7]

/-- The inverse of the Vandermonde matrix for 1², 2², 3² modulo 7. -/
theorem solve (x y z : k) : ∃ b c d : k, x = b+c+d ∧
    y = b*1^2+c*2^2+d*3^2 ∧ z = b*1^4+c*2^4+d*3^4 := by
  refine ⟨5*(x+y+z),5*x+3*y+6*z,5*x+6*y+3*z,?_⟩
  grind

theorem decompose (hn : 6 ≤ n) (hD : D.Monic) (hd : D.natDegree = n)
    (hg : Gaps n D) (h₁ : D = (X-C 1)*D₁) (h₂ : D = (X-C 2)*D₂)
    (h₃ : D = (X-C 3)*D₃) (Δ : k[X]) :
    ∃ (c₁ c₂ c₃ : k) (V F : k[X]),
      Δ = D*V + C c₁*D₁ + C c₂*D₂ + C c₃*D₃ + F ∧ F.natDegree < n ∧ Gaps n F := by
  let R := Δ %ₘ D
  have hr : R.natDegree < n := by
    rw [← hd]
    exact natDegree_modByMonic_lt Δ hD (by rintro rfl; simp at hd; omega)
  obtain ⟨b,c,d,hx,hy,hz⟩ := solve (first n R) (third n D R) (fifth n D R)
  let F := R - C b*D₁ - C c*D₂ - C d*D₃
  refine ⟨b,c,d,Δ /ₘ D,F,?_,?_,?_⟩
  · have he : R + D * (Δ /ₘ D) = Δ := modByMonic_add_div Δ D
    unfold F
    linear_combination -he
  · have bound {P Q : k[X]} {u : k} (hp : P.natDegree < n) (hq : Q.natDegree < n) :
        (P - C u*Q).natDegree < n :=
      (natDegree_sub_le _ _).trans_lt (max_lt hp ((natDegree_C_mul_le _ _).trans_lt hq))
    exact bound (bound (bound hr (quotient_degree hD hd h₁)) (quotient_degree hD hd h₂))
      (quotient_degree hD hd h₃)
  · obtain ⟨b₁,b₃,b₅⟩ := quotient_coeffs hn hD hd hg h₁
    obtain ⟨c₁,c₃,c₅⟩ := quotient_coeffs hn hD hd hg h₂
    obtain ⟨d₁,d₃,d₅⟩ := quotient_coeffs hn hD hd hg h₃
    rw [gaps_iff n D]
    simp only [F, ← smul_eq_C_mul, map_sub, map_smul, smul_eq_mul, hx, hy, hz,
      b₁,b₃,b₅,c₁,c₃,c₅,d₁,d₃,d₅]
    exact ⟨by ring, by ring, by ring⟩

/-- Simultaneous lifting with separate polynomials for the two parities. -/
theorem decompose_parity (hn : 6 ≤ n) (hD : D.Monic) (hd : D.natDegree = n)
    (hg : Gaps n D) (h₁ : D = (X-C 1)*D₁) (h₂ : D = (X-C 2)*D₂)
    (h₃ : D = (X-C 3)*D₃) (Δ : k[X]) :
    ∃ (c₁ c₂ c₃ : k) (V A B : k[X]),
      Δ = D*V + C c₁*D₁ + C c₂*D₂ + C c₃*D₃ +
        (X^(n%2)*A.comp (X^2) + X^(1-n%2)*B.comp (X^2)) ∧
      (∀ i, A.coeff i ≠ 0 → 2*i + n%2 ≤ n) ∧
      (∀ i, B.coeff i ≠ 0 → 2*i + (1-n%2) + 7 ≤ n) := by
  obtain ⟨c₁,c₂,c₃,V,F,h,hf,hg'⟩ := decompose hn hD hd hg h₁ h₂ h₃ Δ
  obtain ⟨A,B,rfl,ha,hb⟩ := split_parity hn hf.le hg'
  exact ⟨c₁,c₂,c₃,V,A,B,h,ha,hb⟩

end Seven

#print axioms quotient_coeffs
#print axioms sum_quotients_iff
#print axioms split_parity
#print axioms decompose
#print axioms decompose_parity

end
end Proofs.Beal.FortyOneGaps
