module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.CharP.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-! # Linear correction in arbitrary odd degree

For degree 2g+1 the missing coefficients have indices n−1, n−3, ...,
n−(2g−1). A weighted sum of the simple quotients D/(X−a) has these
coefficients zero precisely when its first g even moments vanish.
Consequently g parameters with distinct squares allow a unique
correction to the gaps. This works over any field.
-/

@[expose] public section
namespace Proofs.Beal.VariableGaps

open Polynomial
noncomputable section

variable {k : Type*} [Field k] {g n : ℕ} {D Q : k[X]} {a : k}

def Gaps (g n : ℕ) (P : k[X]) : Prop :=
  ∀ i : ℕ, i < g → P.coeff (n-(2*i+1)) = 0

theorem quotient_degree (hD : D.Monic) (hd : D.natDegree = n)
    (hq : D = (X-C a)*Q) : Q.natDegree < n := by
  have nq : Q ≠ 0 := by rintro rfl; exact hD.ne_zero (by simpa using hq)
  rw [hq, natDegree_mul (X_sub_C_ne_zero a) nq, natDegree_X_sub_C] at hd
  omega

private theorem quotient_step (hq : D = (X-C a)*Q) (j : ℕ) (hj : j < n) :
    Q.coeff (n-(j+1)) = D.coeff (n-j) + a * Q.coeff (n-j) := by
  have rec' (m : ℕ) : Q.coeff m = D.coeff (m+1) + a * Q.coeff (m+1) := by
    rw [hq, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, sub_add_cancel]
  rw [rec', show n-(j+1)+1 = n-j by omega]

theorem quotient_first (hn : 0 < n) (hD : D.Monic) (hd : D.natDegree = n)
    (hq : D = (X-C a)*Q) : Q.coeff (n-1) = 1 := by
  have leading : D.coeff n = 1 := hd ▸ hD.coeff_natDegree
  have q0 := coeff_eq_zero_of_natDegree_lt (quotient_degree hD hd hq)
  rw [quotient_step hq 0 hn, Nat.sub_zero, leading, q0, mul_zero, add_zero]

theorem quotient_coeffs (hn : 2*g ≤ n) (hg : Gaps g n D)
    (hq : D = (X-C a)*Q) (i : ℕ) (hi : i+1 < g) :
    Q.coeff (n-(2*(i+1)+1)) = D.coeff (n-2*(i+1)) + a^2 * Q.coeff (n-(2*i+1)) := by
  rw [quotient_step hq (2*(i+1)) (by omega),
    show 2*(i+1) = 2*i+1+1 by omega, quotient_step hq (2*i+1) (by omega),
    hg i (by omega)]
  ring

variable {ι : Type*}

theorem coeff_combo (s : Finset ι) (c : ι → k) (Q : ι → k[X]) (m : ℕ) :
    (∑ j ∈ s, C (c j)*Q j).coeff m = ∑ j ∈ s, c j * (Q j).coeff m := by
  change lcoeff k m (∑ j ∈ s, C (c j)*Q j) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => coeff_C_mul (Q j)

/-- If all preceding even moments vanish, the next gap coefficient
is exactly the corresponding moment. -/
theorem first_unmatched (hn : 2*g ≤ n) (hD : D.Monic) (hd : D.natDegree = n)
    (hg : Gaps g n D) (s : Finset ι) (c a : ι → k) (Q : ι → k[X])
    (hq : ∀ j ∈ s, D = (X-C (a j))*Q j) (i : ℕ) (hi : i < g)
    (prev : ∀ u : ℕ, u < i → (∑ j ∈ s, c j * (a j ^ 2) ^ u) = 0) :
    (∑ j ∈ s, c j * (Q j).coeff (n-(2*i+1))) = ∑ j ∈ s, c j * (a j ^ 2) ^ i := by
  induction i generalizing c with
  | zero =>
    exact Finset.sum_congr rfl fun j hj => by
      simp [quotient_first (by omega : 0 < n) hD hd (hq j hj)]
  | succ i ih =>
    have van : (∑ j ∈ s, c j) = 0 := by simpa using prev 0 (by omega)
    have shift (u : ℕ) :
        (∑ j ∈ s, c j * a j ^ 2 * (a j ^ 2) ^ u) = ∑ j ∈ s, c j * (a j ^ 2) ^ (u+1) := by
      simp only [pow_succ', mul_assoc]
    have step := ih (fun j => c j * a j ^ 2) (by omega) (fun u hu =>
      (shift u).trans (prev _ (by omega)))
    calc
      _ = (∑ j ∈ s, c j) * D.coeff (n-2*(i+1)) +
          ∑ j ∈ s, c j * a j ^ 2 * (Q j).coeff (n-(2*i+1)) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro j hj
        rw [quotient_coeffs hn hg (hq j hj) i hi, mul_add, mul_assoc]
      _ = _ := by rw [van, zero_mul, zero_add, step, shift]

theorem sum_quotients_iff (hn : 2*g ≤ n) (hD : D.Monic) (hd : D.natDegree = n)
    (hg : Gaps g n D) (s : Finset ι) (c a : ι → k) (Q : ι → k[X])
    (hq : ∀ j ∈ s, D = (X-C (a j))*Q j) :
    Gaps g n (∑ j ∈ s, C (c j)*Q j) ↔
      ∀ i : ℕ, i < g → (∑ j ∈ s, c j * (a j ^ 2) ^ i) = 0 := by
  have step := first_unmatched hn hD hd hg s c a Q hq
  simp only [Gaps, coeff_combo]
  constructor
  · intro gap i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      rw [← step i hi (fun u hu => ih u hu (by omega))]
      exact gap i hi
  · intro hm i hi
    rw [step i hi (fun u _ => hm u (by omega)), hm i hi]

theorem support_iff (hn : 2*g ≤ n) (P : k[X]) :
    P.natDegree ≤ n ∧ Gaps g n P ↔
      ∀ i : ℕ, P.coeff i ≠ 0 → i ≤ n ∧ (i % 2 ≠ n % 2 → i + (2*g+1) ≤ n) := by
  constructor
  · rintro ⟨hd,hg⟩ i hi
    have bound : i ≤ n :=
      le_of_not_gt fun h => hi (coeff_eq_zero_of_natDegree_lt (hd.trans_lt h))
    refine ⟨bound, ?_⟩
    intro ho
    by_contra h
    have hs := hg ((n-i)/2) (by omega)
    rw [show n-(2*((n-i)/2)+1) = i by omega] at hs
    exact hi hs
  · intro h
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi =>
      by_contra fun nz => hi.not_ge (h i nz).1, ?_⟩
    intro i hi
    by_contra nz
    have := h _ nz
    omega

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
theorem split_parity (hn : 2*g ≤ n) {P : k[X]} (hd : P.natDegree ≤ n) (hg : Gaps g n P) :
    ∃ A B : k[X],
      P = X^(n%2)*A.comp (X^2) + X^(1-n%2)*B.comp (X^2) ∧
      (∀ i, A.coeff i ≠ 0 → 2*i + n%2 ≤ n) ∧
      (∀ i, B.coeff i ≠ 0 → 2*i + (1-n%2) + (2*g+1) ≤ n) := by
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

section Correction

/-- Map a tuple of multiplicities to the gap coefficients of its
linear combination of quotients. -/
def gapMap (n : ℕ) (Q : Fin g → k[X]) : (Fin g → k) →ₗ[k] (Fin g → k) where
  toFun c i := ∑ j, c j * (Q j).coeff (n-(2*i.val+1))
  map_add' c d := by
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' t c := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

variable (a : Fin g → k) (Q : Fin g → k[X])

/-- Invertibility is equivalent to that of the Vandermonde matrix of
the squares, by triangularity of the gap coefficients. -/
theorem gapMap_bijective (hn : 2*g ≤ n) (hD : D.Monic) (hd : D.natDegree = n)
    (hg : Gaps g n D) (ha : Function.Injective (fun i => (a i)^2))
    (hq : ∀ i, D = (X-C (a i))*Q i) : Function.Bijective (gapMap n Q) := by
  have inj : Function.Injective (gapMap n Q) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro c hc
    have h : Gaps g n (∑ j, C (c j) * Q j) := by
      intro i hi
      rw [coeff_combo]
      exact congrFun hc ⟨i,hi⟩
    have hm := (sum_quotients_iff hn hD hd hg Finset.univ c a Q (fun i _ => hq i)).mp h
    exact Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ha (fun i => hm _ i.isLt)
  exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩

/-- For every polynomial R there is exactly one choice of weights
that removes its g missing powers. -/
theorem solve (hn : 2*g ≤ n) (hD : D.Monic) (hd : D.natDegree = n)
    (hg : Gaps g n D) (ha : Function.Injective (fun i => (a i)^2))
    (hq : ∀ i, D = (X-C (a i))*Q i) (R : k[X]) :
    ∃! c : Fin g → k, Gaps g n (R - ∑ j, C (c j) * Q j) := by
  let r : Fin g → k := fun i => R.coeff (n-(2*i.val+1))
  obtain ⟨inj,surj⟩ := gapMap_bijective a Q hn hD hd hg ha hq
  obtain ⟨c,hc⟩ := surj r
  refine ⟨c, ?_, ?_⟩
  · intro i hi
    rw [coeff_sub,coeff_combo,sub_eq_zero]
    exact (congrFun hc ⟨i,hi⟩).symm
  · intro b hb
    apply inj
    rw [hc]
    funext i
    have h := hb _ i.isLt
    rw [coeff_sub,coeff_combo,sub_eq_zero] at h
    exact h.symm

end Correction

theorem decompose (hn : 2*g ≤ n) (hgpos : 0 < g) (hD : D.Monic) (hd : D.natDegree = n)
    (hg : Gaps g n D) (a : Fin g → k) (Q : Fin g → k[X])
    (ha : Function.Injective (fun i => (a i)^2)) (hq : ∀ i, D = (X-C (a i))*Q i)
    (Δ : k[X]) :
    ∃ (c : Fin g → k) (V F : k[X]),
      Δ = D*V + (∑ j, C (c j)*Q j) + F ∧ F.natDegree < n ∧ Gaps g n F := by
  let R := Δ %ₘ D
  have hr : R.natDegree < n := by
    rw [← hd]
    exact natDegree_modByMonic_lt Δ hD (by rintro rfl; simp at hd; omega)
  obtain ⟨c,hc,_⟩ := solve a Q hn hD hd hg ha hq R
  refine ⟨c, Δ /ₘ D, _, ?_, ?_, hc⟩
  · have he : R + D * (Δ /ₘ D) = Δ := modByMonic_add_div Δ D
    rw [add_assoc, add_sub_cancel, add_comm]
    exact he.symm
  · apply (natDegree_sub_le _ _).trans_lt
    refine max_lt hr ?_
    have bound : (∑ j, C (c j)*Q j).natDegree ≤ n-1 := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      apply (natDegree_C_mul_le _ _).trans
      have := quotient_degree hD hd (hq i)
      omega
    omega

/-- Simultaneously correct the moving points and the two polynomial
parities in odd degree 2g+1. -/
theorem decompose_parity (hn : 2*g ≤ n) (hgpos : 0 < g) (hD : D.Monic)
    (hd : D.natDegree = n) (hg : Gaps g n D) (a : Fin g → k) (Q : Fin g → k[X])
    (ha : Function.Injective (fun i => (a i)^2)) (hq : ∀ i, D = (X-C (a i))*Q i)
    (Δ : k[X]) :
    ∃ (c : Fin g → k) (V A B : k[X]),
      Δ = D*V + (∑ j, C (c j)*Q j) +
        (X^(n%2)*A.comp (X^2) + X^(1-n%2)*B.comp (X^2)) ∧
      (∀ i, A.coeff i ≠ 0 → 2*i + n%2 ≤ n) ∧
      (∀ i, B.coeff i ≠ 0 → 2*i + (1-n%2) + (2*g+1) ≤ n) := by
  obtain ⟨c,V,F,h,hf,hg'⟩ := decompose hn hgpos hD hd hg a Q ha hq Δ
  obtain ⟨A,B,rfl,ha',hb⟩ := split_parity hn hf.le hg'
  exact ⟨c,V,A,B,h,ha',hb⟩

/-- In characteristic q>2g the first g positive integers already
have pairwise distinct squares, also when q=2g+1. -/
theorem centers_injective (k : Type*) [Field k] (q : ℕ) [CharP k q] (hg : 2*g < q) :
    Function.Injective (fun i : Fin g => ((↑(i.val+1) : k)^2)) := by
  intro i j hij
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hij with he | he
  · have h := CharP.natCast_injOn_Iio k q
      (show i.val+1 ∈ Set.Iio q from show i.val+1 < q by omega)
      (show j.val+1 ∈ Set.Iio q from show j.val+1 < q by omega) he
    exact Fin.ext (by omega)
  · have s : ((↑((i.val+1)+(j.val+1)) : k)) = 0 := by
      rw [Nat.cast_add, he, neg_add_cancel]
    have := Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff k q _).mp s)
    omega

theorem centers_nonzero (k : Type*) [Field k] (q : ℕ) [CharP k q] (hg : 2*g < q)
    (i : Fin g) : (↑(i.val+1) : k) ≠ 0 := by
  intro he
  have := Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff k q _).mp he)
  omega

#print axioms sum_quotients_iff
#print axioms gapMap_bijective
#print axioms solve
#print axioms decompose_parity
#print axioms centers_injective
#print axioms centers_nonzero

end
end Proofs.Beal.VariableGaps
