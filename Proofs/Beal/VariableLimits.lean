module

public import Proofs.Beal.VariableCusp
public import Mathlib.RingTheory.AdicCompletion.Basic

/-! # Adic limits in the parameter ring and bounded polynomial spaces

Completeness of the coefficients suffices. We take the limits one
coefficient at a time and use separatedness to preserve the support
constraints. The ambient polynomial ring need not be complete.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp

open Polynomial Submodule
noncomputable section
variable {R : Type*} [CommRing R]

theorem poly_pow_dvd_iff (q m : ℕ) (P : R[X]) :
    (q:R[X])^m ∣ P ↔ ∀ i, (q:R)^m ∣ P.coeff i := by
  simpa only [map_pow, map_natCast] using C_dvd_iff_dvd_coeff ((q:R)^m) P

/-- Reduction at precision m. -/
abbrev reduction (q m : ℕ) : R →+* R ⧸ Ideal.span {(q:R)^m} :=
  Ideal.Quotient.mk _

theorem reduction_zero (q m : ℕ) (x : R) : reduction q m x = 0 ↔ (q:R)^m ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem reduction_eq (q m : ℕ) (x y : R) :
    reduction q m x = reduction q m y ↔ (q:R)^m ∣ x-y := by
  rw [← sub_eq_zero, ← map_sub, reduction_zero]

theorem poly_reduction_zero (q m : ℕ) (P : R[X]) :
    red (reduction q m) P = 0 ↔ (q:R[X])^m ∣ P := by
  rw [poly_pow_dvd_iff]
  change P.map (reduction q m) = 0 ↔ _
  simp only [← reduction_zero]
  constructor
  · intro h i
    rw [← coeff_map, h, coeff_zero]
  · intro h
    ext i : 2
    rw [coeff_map, h, coeff_zero]

theorem poly_reduction_eq (q m : ℕ) (P Q : R[X]) :
    red (reduction q m) P = red (reduction q m) Q ↔ (q:R[X])^m ∣ P-Q := by
  rw [← sub_eq_zero, ← map_sub, poly_reduction_zero]

private theorem smod_iff (q m : ℕ) (x y : R) :
    x ≡ y [SMOD ((Ideal.span {(q:R)})^m • ⊤ : Submodule R R)] ↔ (q:R)^m ∣ x-y := by
  rw [SModEq.sub_mem]
  change x-y ∈ (Ideal.span {(q:R)})^m * ⊤ ↔ _
  rw [Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

variable {q : ℕ}

section Separation
variable [IsHausdorff (Ideal.span {(q:R)}) R]

theorem separated {x : R} (h : ∀ i : ℕ, (q:R)^(i+1) ∣ x) : x = 0 := by
  apply IsHausdorff.haus' (I := Ideal.span {(q:R)})
  intro i
  rw [smod_iff, sub_zero]
  exact (pow_dvd_pow _ (Nat.le_succ i)).trans (h i)

theorem poly_separated {P : R[X]} (h : ∀ i : ℕ, (q:R[X])^(i+1) ∣ P) : P = 0 := by
  ext j : 2
  rw [coeff_zero]
  exact separated (q:=q) fun i => (poly_pow_dvd_iff _ _ _).mp (h i) j

theorem poly_limit_coeff_zero {f : ℕ → R[X]} {P : R[X]} {j : ℕ}
    (hf : ∀ i, (f i).coeff j = 0)
    (hz : ∀ i, (q:R[X])^(i+1) ∣ P-f i) : P.coeff j = 0 := by
  apply separated (q:=q)
  intro i
  simpa only [coeff_sub, hf, sub_zero] using (poly_pow_dvd_iff _ _ _).mp (hz i) j

end Separation

section Convergence
variable [IsPrecomplete (Ideal.span {(q:R)}) R]

/-- Shift the sequence by one index so that f i corresponds to precision i+1. -/
theorem exists_limit {f : ℕ → R} (step : ∀ i, (q:R)^(i+1) ∣ f (i+1)-f i) :
    ∃ x : R, ∀ i, (q:R)^(i+1) ∣ x-f i := by
  let I := Ideal.span {(q:R)}
  let u := fun i : ℕ => f (i-1)
  have hc : AdicCompletion.IsAdicCauchy I R u := by
    rw [AdicCompletion.isAdicCauchy_iff]
    intro i
    apply SModEq.symm
    rw [smod_iff]
    cases i with
    | zero => simp
    | succ i => exact step i
  obtain ⟨x,hx⟩ := IsPrecomplete.prec' u hc
  exact ⟨x,fun i => (smod_iff q (i+1) x (f i)).mp (hx (i+1)).symm⟩

theorem point_limit {K : Type*} [CommRing K] {π : R →+* K} (hπ : (q:K) = 0)
    {f : ℕ → R} {u : K} (res : ∀ i, π (f i) = u)
    (step : ∀ i, (q:R)^(i+1) ∣ f (i+1)-f i) :
    ∃ x : R, π x = u ∧ ∀ i, (q:R)^(i+1) ∣ x-f i := by
  obtain ⟨x,hx⟩ := exists_limit step
  refine ⟨x,?_,hx⟩
  have h := map_dvd π (hx 0)
  rw [pow_one,map_natCast,hπ,map_sub,res,zero_dvd_iff,sub_eq_zero] at h
  exact h

end Convergence

private theorem coeff_sum_of_bound (n : ℕ) (f : ℕ → R)
    (hf : ∀ i, n < i → f i = 0) (i : ℕ) :
    (∑ j ∈ Finset.range (n+1), monomial j (f j)).coeff i = f i := by
  simp only [finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range]
  split
  · rfl
  · exact (hf i (by omega)).symm

variable [IsAdicComplete (Ideal.span {(q:R)}) R]

/-- The limit of a Cauchy sequence of polynomials of bounded degree
is a polynomial of the same degree bound. -/
theorem exists_poly_limit (n : ℕ) (f : ℕ → R[X]) (hd : ∀ i, (f i).natDegree ≤ n)
    (step : ∀ i, (q:R[X])^(i+1) ∣ f (i+1)-f i) :
    ∃ P : R[X], P.natDegree ≤ n ∧ ∀ i, (q:R[X])^(i+1) ∣ P-f i := by
  have compat (j i : ℕ) : (q:R)^(i+1) ∣ (f (i+1)).coeff j - (f i).coeff j := by
    rw [← coeff_sub]
    exact (poly_pow_dvd_iff _ _ _).mp (step i) j
  choose c hc using fun j => exists_limit (f:=fun i => (f i).coeff j) (compat j)
  have bound (j : ℕ) (hj : n < j) : c j = 0 := by
    apply separated (q:=q)
    intro i
    simpa only [coeff_eq_zero_of_natDegree_lt ((hd i).trans_lt hj), sub_zero] using hc j i
  let P := ∑ j ∈ Finset.range (n+1), monomial j (c j)
  have eq (j : ℕ) : P.coeff j = c j := coeff_sum_of_bound n c bound j
  refine ⟨P, natDegree_le_iff_coeff_eq_zero.mpr ?_, ?_⟩
  · exact fun j hj => (eq j).trans (bound j hj)
  · intro i
    apply (poly_pow_dvd_iff _ _ _).mpr
    intro j
    rw [coeff_sub, eq]
    exact hc j i

theorem fit_limit {n a : ℕ} {f : ℕ → R[X]} (fits : ∀ i, Fits n a (f i))
    (step : ∀ i, (q:R[X])^(i+1) ∣ f (i+1)-f i) :
    ∃ P : R[X], Fits n a P ∧ ∀ i, (q:R[X])^(i+1) ∣ P-f i := by
  have bound (i : ℕ) : (f i).natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_contra nz
    have := fits i j nz
    omega
  obtain ⟨P,_,limit⟩ := exists_poly_limit n f bound step
  refine ⟨P,?_,limit⟩
  intro j hj
  by_contra h
  exact hj (poly_limit_coeff_zero (fun i => by_contra fun e => h (fits i j e)) limit)

#print axioms reduction_zero
#print axioms poly_reduction_zero
#print axioms separated
#print axioms poly_separated
#print axioms exists_limit
#print axioms point_limit
#print axioms exists_poly_limit
#print axioms fit_limit

end
end Proofs.Beal.VariableCusp
