module

public import Proofs.Beal.FortyOneFields
import Mathlib.Tactic

/-! # Coefficient limits at the prime seven

In the unramified Witt ring a sequence compatible to precision m+1
determines its m-th Witt coordinate at stage m. For polynomials of
bounded degree this construction gives a polynomial limit. Both the
lifts from the residue field and limits preserve Frobenius symmetry.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneLimits

open Polynomial
open FortyOneFields (integerFrob)
open FortyOneWitt (W K residue)
noncomputable section

theorem poly_dvd_iff (a : ℕ) (P : W[X]) :
    (7 : W[X])^a ∣ P ↔ ∀ i, (7 : W)^a ∣ P.coeff i := by
  simpa only [map_pow, map_ofNat] using C_dvd_iff_dvd_coeff ((7 : W)^a) P

theorem poly_seven_dvd_iff (P : W[X]) : (7 : W[X]) ∣ P ↔ P.map residue = 0 := by
  rw [← pow_one (7 : W[X]), poly_dvd_iff]
  simp only [pow_one, ← FortyOneWitt.residue_zero]
  constructor
  · intro h
    ext i : 2
    rw [coeff_map, h, coeff_zero]
  · intro h i
    rw [← coeff_map, h, coeff_zero]

theorem witt_dvd_iff (a : ℕ) (x y : W) :
    (7 : W)^a ∣ x - y ↔ ∀ i < a, x.coeff i = y.coeff i := by
  rw [WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]
  simpa only [Ideal.mem_span_singleton, Nat.cast_ofNat] using
    WittVector.mem_span_p_pow_iff_le_coeff_eq_zero (p := 7) (x-y) a

theorem separated {x : W} (h : ∀ m : ℕ, (7 : W)^(m+1) ∣ x) : x = 0 := by
  apply WittVector.ext
  intro i
  exact (witt_dvd_iff (i+1) x 0).mp (by rw [sub_zero]; exact h i) i (Nat.lt_succ_self i)

theorem poly_separated {P : W[X]} (h : ∀ m : ℕ, (7 : W[X])^(m+1) ∣ P) : P = 0 := by
  ext i : 2
  rw [coeff_zero]
  exact separated fun m => (poly_dvd_iff _ _).mp (h m) i

theorem exists_limit (f : ℕ → W) (h : ∀ m, (7 : W)^(m+1) ∣ f (m+1) - f m) :
    ∃ z : W, ∀ m, (7 : W)^(m+1) ∣ z - f m := by
  refine ⟨WittVector.mk 7 (fun i => (f i).coeff i), fun m =>
    (witt_dvd_iff _ _ _).mpr fun i hi => ?_⟩
  change (f i).coeff i = (f m).coeff i
  have le := Nat.le_of_lt_succ hi
  clear hi
  induction m, le using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    exact ih.trans ((witt_dvd_iff _ _ _).mp (h j) i (Nat.lt_succ_of_le hj)).symm

theorem limit_fixed {f : ℕ → W} {z : W}
    (hf : ∀ m, integerFrob (f m) = f m)
    (hz : ∀ m, (7 : W)^(m+1) ∣ z - f m) : integerFrob z = z := by
  apply sub_eq_zero.mp
  apply separated
  intro m
  have h := map_dvd integerFrob (hz m)
  rw [map_pow, map_ofNat, map_sub, hf] at h
  simpa only [sub_sub_sub_cancel_right] using dvd_sub h (hz m)

private theorem coeff_sum_of_bound (n : ℕ) (f : ℕ → W)
    (hf : ∀ i, n < i → f i = 0) (i : ℕ) :
    (∑ j ∈ Finset.range (n+1), monomial j (f j)).coeff i = f i := by
  simp only [finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range]
  split
  · rfl
  · exact (hf i (by omega)).symm

/-- Bounded degree prevents the limit from acquiring an infinite tail. -/
theorem exists_poly_limit (n : ℕ) (f : ℕ → W[X]) (hd : ∀ m, (f m).natDegree ≤ n)
    (h : ∀ m, (7 : W[X])^(m+1) ∣ f (m+1) - f m) :
    ∃ z : W[X], z.natDegree ≤ n ∧ ∀ m, (7 : W[X])^(m+1) ∣ z - f m := by
  have step (i m : ℕ) : (7 : W)^(m+1) ∣ (f (m+1)).coeff i - (f m).coeff i := by
    rw [← coeff_sub]
    exact (poly_dvd_iff _ _).mp (h m) i
  choose c hc using fun i => exists_limit (fun m => (f m).coeff i) (step i)
  have bound (i : ℕ) (hi : n < i) : c i = 0 := by
    apply separated
    intro m
    simpa only [coeff_eq_zero_of_natDegree_lt ((hd m).trans_lt hi), sub_zero] using hc i m
  let z := ∑ j ∈ Finset.range (n+1), monomial j (c j)
  have eq (i : ℕ) : z.coeff i = c i := coeff_sum_of_bound n c bound i
  refine ⟨z, natDegree_le_iff_coeff_eq_zero.mpr ?_, ?_⟩
  · exact fun i hi => (eq i).trans (bound i hi)
  · intro m
    apply (poly_dvd_iff _ _).mpr
    intro i
    rw [coeff_sub, eq]
    exact hc i m

theorem poly_limit_coeff_zero {f : ℕ → W[X]} {z : W[X]} {i : ℕ}
    (hf : ∀ m, (f m).coeff i = 0)
    (hz : ∀ m, (7 : W[X])^(m+1) ∣ z - f m) : z.coeff i = 0 := by
  apply separated
  intro m
  simpa only [coeff_sub, hf, sub_zero] using (poly_dvd_iff _ _).mp (hz m) i

theorem poly_limit_fixed {f : ℕ → W[X]} {z : W[X]}
    (hf : ∀ m, (f m).map integerFrob = f m)
    (hz : ∀ m, (7 : W[X])^(m+1) ∣ z - f m) : z.map integerFrob = z := by
  ext i : 2
  rw [coeff_map]
  apply limit_fixed (f := fun m => (f m).coeff i)
  · intro m
    rw [← coeff_map, hf]
  · intro m
    rw [← coeff_sub]
    exact (poly_dvd_iff _ _).mp (hz m) i

def lift (a : K) : W := WittVector.teichmuller 7 a

theorem residue_lift (a : K) : residue (lift a) = a := rfl

theorem lift_zero : lift 0 = 0 := WittVector.teichmuller_zero 7

theorem lift_fixed {a : K} (ha : iterateFrobenius K 7 20 a = a) :
    integerFrob (lift a) = lift a := by
  rw [lift, FortyOneFields.integerFrob, WittVector.map_teichmuller, ha]

/-- Coefficientwise Teichmüller representatives, with the same support. -/
def liftPoly (P : K[X]) : W[X] :=
  ∑ j ∈ Finset.range (P.natDegree+1), monomial j (lift (P.coeff j))

theorem coeff_liftPoly (P : K[X]) (i : ℕ) : (liftPoly P).coeff i = lift (P.coeff i) :=
  coeff_sum_of_bound P.natDegree (fun j => lift (P.coeff j))
    (fun _ hj => by rw [coeff_eq_zero_of_natDegree_lt hj, lift_zero]) i

theorem residue_liftPoly (P : K[X]) : (liftPoly P).map residue = P := by
  ext i : 2
  rw [coeff_map, coeff_liftPoly, residue_lift]

theorem support_liftPoly (P : K[X]) : (liftPoly P).support = P.support := by
  ext i
  simp only [mem_support_iff, coeff_liftPoly]
  exact not_congr ⟨fun h => by rw [← residue_lift (P.coeff i), h, map_zero],
    fun h => by rw [h, lift_zero]⟩

theorem natDegree_liftPoly (P : K[X]) : (liftPoly P).natDegree = P.natDegree := by
  rw [natDegree, natDegree, degree, degree, support_liftPoly]

theorem liftPoly_fixed {P : K[X]} (hp : P.map (iterateFrobenius K 7 20) = P) :
    (liftPoly P).map integerFrob = liftPoly P := by
  ext i : 2
  rw [coeff_map, coeff_liftPoly]
  exact lift_fixed (by rw [← coeff_map, hp])

#print axioms separated
#print axioms exists_limit
#print axioms exists_poly_limit
#print axioms poly_limit_fixed
#print axioms liftPoly_fixed

end
end Proofs.Beal.FortyOneLimits
