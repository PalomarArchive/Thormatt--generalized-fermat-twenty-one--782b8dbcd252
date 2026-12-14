module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Proofs.Beal.FortyOneLocalMatrix
import Mathlib.Tactic

/-! # Local logarithmic derivatives for the conductor-287 units

Write ξ = 1 + T. The operator (1+X)d/dX on power series loses at most
one degree of precision. This allows the first five logarithmic
derivatives at zero to be read from an identity modulo X⁶. Derivatives
are taken before reducing to the quotient.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneDerivatives

open PowerSeries Finset
open FortyOneLocalMatrix (D)
open scoped PowerSeries
noncomputable section

variable {K : Type*} [Field K]

abbrev modulus (K : Type*) [Field K] := Ideal.span {(X : K⟦X⟧)^6}
abbrev Truncated (K : Type*) [Field K] := K⟦X⟧ ⧸ modulus K
abbrev reduce (K : Type*) [Field K] : K⟦X⟧ →+* Truncated K := Ideal.Quotient.mk (modulus K)
abbrev T (K : Type*) [Field K] : Truncated K := reduce K X
abbrev scalar : K →+* Truncated K := (reduce K).comp C

theorem sixth_zero (K : Type*) [Field K] : T K ^ 6 = 0 := by
  rw [T, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem scalar_injective : Function.Injective (scalar : K →+* Truncated K) := by
  intro a b eq
  have h : X^6 ∣ C a - C b := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp eq)
  have hz := X_dvd_iff.mp ((dvd_pow_self _ (by decide : 6 ≠ 0)).trans h)
  simpa [sub_eq_zero] using hz

instance [CharP K 7] : CharP (Truncated K) 7 := charP_of_injective_ringHom scalar_injective 7

def residueFactor (u : K) (b : ℕ) := 1 - scalar u * (1 + T K)^b

private def delta (f : K⟦X⟧) := (1+X) * derivative f

private theorem delta_mul (f g : K⟦X⟧) :
    delta (f*g) = delta f * g + f * delta g := by
  simp only [delta, Derivation.leibniz, smul_eq_mul]
  ring

private theorem delta_add (f g : K⟦X⟧) :
    delta (f+g) = delta f + delta g := by simp [delta, mul_add]

private theorem delta_sub (f g : K⟦X⟧) :
    delta (f-g) = delta f - delta g := by simp [delta, mul_sub]

private theorem delta_neg (f : K⟦X⟧) : delta (-f) = -delta f := by simp [delta]

private theorem delta_pow (f : K⟦X⟧) (n : ℕ) :
    delta (f^n) = n * f^(n-1) * delta f := by
  rw [delta, derivative_pow, delta]
  ring

private theorem delta_inv (f : K⟦X⟧) :
    delta f⁻¹ = -(f⁻¹)^2 * delta f := by
  rw [delta, derivative_inv', delta]
  ring

private theorem delta_nat (b : ℕ) : delta (b : K⟦X⟧) = 0 := by
  rw [← map_natCast (C : K →+* K⟦X⟧), delta, derivative_C, mul_zero]

private theorem delta_one : delta (1 : K⟦X⟧) = 0 := by rw [delta, derivative_one, mul_zero]

private theorem delta_prec {f : K⟦X⟧} {n : ℕ} (h : X^(n+1) ∣ f) :
    X^n ∣ delta f := by
  obtain ⟨g, rfl⟩ := h
  rw [delta_mul, delta_pow, Nat.add_sub_cancel, pow_succ X]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _)
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _)

private def logD (f : K⟦X⟧) := delta f * f⁻¹

private theorem mul_logD (f : K⟦X⟧) (hf : constantCoeff f ≠ 0) : f * logD f = delta f := by
  rw [logD, mul_left_comm, PowerSeries.mul_inv_cancel _ hf, mul_one]

private theorem logD_mul (f g : K⟦X⟧) (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0) :
    logD (f*g) = logD f + logD g := by
  have hu : constantCoeff (f*g) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hf hg
  apply mul_left_cancel₀ (show f*g ≠ 0 from fun h => hu (h ▸ map_zero _))
  rw [mul_logD _ hu, delta_mul, ← mul_logD f hf, ← mul_logD g hg]
  ring

private def atZero : ℕ → K⟦X⟧ → K
  | 0, f => constantCoeff f
  | n+1, f => atZero n (delta f)

private theorem atZero_add (n : ℕ) (f g : K⟦X⟧) :
    atZero n (f+g) = atZero n f + atZero n g := by
  induction n generalizing f g with
  | zero => exact map_add constantCoeff f g
  | succ n ih => rw [atZero, delta_add, ih, atZero, atZero]

private theorem atZero_vanish {n : ℕ} {f : K⟦X⟧} (h : X^(n+1) ∣ f) : atZero n f = 0 := by
  induction n generalizing f with
  | zero => rw [pow_one] at h; exact X_dvd_iff.mp h
  | succ n ih => exact ih (delta_prec h)

private def moment (m : ℕ) (f : K⟦X⟧) := atZero (m-1) (logD f)

private theorem moment_mul (m : ℕ) (f g : K⟦X⟧)
    (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0) :
    moment m (f*g) = moment m f + moment m g := by
  rw [moment, logD_mul f g hf hg, atZero_add]
  rfl

private theorem moment_one (m : ℕ) : moment m (1 : K⟦X⟧) = 0 := by
  have h : constantCoeff (1 : K⟦X⟧) ≠ 0 := by simp
  have eq := moment_mul m _ _ h h
  rw [one_mul] at eq
  exact (add_eq_left.mp eq.symm)

private theorem moment_pow (m : ℕ) (f : K⟦X⟧) (hf : constantCoeff f ≠ 0) (n : ℕ) :
    moment m (f^n) = (n : K) * moment m f := by
  induction n with
  | zero => simp [moment_one]
  | succ n ih =>
    rw [pow_succ, moment_mul m _ f (by rw [map_pow]; exact pow_ne_zero _ hf) hf, ih,
      Nat.cast_succ, add_mul, one_mul]

private theorem moment_prod {I : Type*} (m : ℕ) (f : I → K⟦X⟧)
    (hf : ∀ i, constantCoeff (f i) ≠ 0) (s : Finset I) :
    moment m (∏ i ∈ s, f i) = ∑ i ∈ s, moment m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [moment_one]
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi,
      moment_mul m _ _ (hf i) (by rw [map_prod]; exact prod_ne_zero_iff.mpr fun j _ => hf j), ih]

private theorem same_moment [Algebra (ZMod 7) K] (f g : K⟦X⟧)
    (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0)
    {y : Truncated K} (h : reduce K f = y^7 * reduce K g) {m : ℕ} (hm : m ≤ 5) :
    moment m f = moment m g := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
  change reduce K f = (reduce K w)^7 * reduce K g at h
  rw [←map_pow, ←map_mul] at h
  have h6 : X^6 ∣ f - w^7*g := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have h5 : X^5 ∣ delta (f - w^7*g) - (f - w^7*g)*logD g :=
    dvd_sub (delta_prec h6) (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by decide : 5 ≤ 6)).trans h6) _)
  have seven : (7 : K⟦X⟧) = 0 := by
    have h7 : (7 : K) = 0 := by
      rw [←map_ofNat (algebraMap (ZMod 7) K) 7, show (7 : ZMod 7) = 0 by decide, map_zero]
    rw [←map_ofNat (C : K →+* K⟦X⟧) 7, h7, map_zero]
  have eq : delta (f - w^7*g) - (f - w^7*g)*logD g = f * (logD f - logD g) := by
    rw [delta_sub, delta_mul, delta_pow, Nat.cast_ofNat, seven,
      ←mul_logD f hf, ←mul_logD g hg]
    ring
  rw [eq] at h5
  have div : X^5 ∣ logD f - logD g := by
    have h' := dvd_mul_of_dvd_right h5 f⁻¹
    rwa [←mul_assoc, PowerSeries.inv_mul_cancel _ hf, one_mul] at h'
  have zero := atZero_vanish (n:=m-1) ((pow_dvd_pow _ (by omega : m-1+1 ≤ 5)).trans div)
  have add := atZero_add (m-1) (logD f - logD g) (logD g)
  rw [sub_add_cancel, zero, zero_add] at add
  exact add

private def weight (u : K) (b : ℕ) : K⟦X⟧ := C u * (1+X)^b
private def factor (u : K) (b : ℕ) := 1 - weight u b
private def ratio (u : K) (b : ℕ) := weight u b * (factor u b)⁻¹

private theorem coeff_factor (u : K) (b : ℕ) :
    constantCoeff (factor u b) = 1-u := by simp [factor, weight]

private theorem delta_weight (u : K) (b : ℕ) : delta (weight u b) = b * weight u b := by
  cases b with
  | zero => simp [weight, delta]
  | succ b =>
    have h : delta (C u) = 0 := by simp [delta]
    have d : delta (1+X : K⟦X⟧) = 1+X := by simp [delta]
    rw [weight, delta_mul, h, delta_pow, d, Nat.add_sub_cancel, pow_succ (1+X)]
    ring

private theorem delta_factor (u : K) (b : ℕ) : delta (factor u b) = -(b * weight u b) := by
  rw [factor, delta_sub, delta_one, delta_weight, zero_sub]

private theorem first (u : K) (b : ℕ) : logD (factor u b) = -b * ratio u b := by
  rw [logD, delta_factor, ratio]
  ring

private theorem delta_ratio (u : K) (b : ℕ) :
    delta (ratio u b) = b * (ratio u b + ratio u b ^ 2) := by
  rw [ratio, delta_mul, delta_inv, delta_factor, delta_weight]
  ring

private theorem delta_num (n : ℕ) [n.AtLeastTwo] : delta (ofNat(n) : K⟦X⟧) = 0 :=
  delta_nat n

private theorem second (u : K) (b : ℕ) :
    delta (logD (factor u b)) = -(b:K⟦X⟧)^2 * (ratio u b + ratio u b ^ 2) := by
  rw [first, delta_mul, delta_neg, delta_nat, delta_ratio]
  ring

private theorem third (u : K) (b : ℕ) :
    delta (delta (logD (factor u b))) =
      -(b:K⟦X⟧)^3 * (ratio u b + 3 * ratio u b ^ 2 + 2 * ratio u b ^ 3) := by
  rw [second]
  simp only [delta_mul, delta_neg, delta_pow, delta_nat, delta_add, delta_ratio, Nat.cast_ofNat]
  ring

private theorem fourth (u : K) (b : ℕ) :
    delta (delta (delta (logD (factor u b)))) =
      -(b:K⟦X⟧)^4 * (ratio u b + 7 * ratio u b ^ 2 + 12 * ratio u b ^ 3 +
        6 * ratio u b ^ 4) := by
  rw [third]
  simp only [delta_mul, delta_neg, delta_pow, delta_nat, delta_num, delta_add,
    delta_ratio, Nat.cast_ofNat]
  ring

private theorem fifth (u : K) (b : ℕ) :
    delta (delta (delta (delta (logD (factor u b))))) =
      -(b:K⟦X⟧)^5 * (ratio u b + 15 * ratio u b ^ 2 + 50 * ratio u b ^ 3 +
        60 * ratio u b ^ 4 + 24 * ratio u b ^ 5) := by
  rw [fourth]
  simp only [delta_mul, delta_neg, delta_pow, delta_nat, delta_num, delta_add,
    delta_ratio, Nat.cast_ofNat]
  ring

private theorem factor_moment {u : K} (hu : u ≠ 1) (b : ℕ) {m : ℕ}
    (hm : m = 1 ∨ m = 3 ∨ m = 5) : moment m (factor u b) = (b:K)^m * D m u := by
  have r : constantCoeff (ratio u b) = u / (1-u) := by simp [ratio, factor, weight, div_eq_mul_inv]
  have ne : 1-u ≠ 0 := sub_ne_zero.mpr hu.symm
  rcases hm with rfl | rfl | rfl
  · change constantCoeff (logD (factor u b)) = _
    rw [first, map_mul, map_neg, map_natCast, r]
    simp only [D, pow_one]
    ring
  · change constantCoeff (delta (delta (logD (factor u b)))) = _
    rw [third]
    simp only [map_mul, map_neg, map_natCast, map_pow, map_add, map_ofNat, r, D]
    field_simp
    ring
  · change constantCoeff (delta (delta (delta (delta (logD (factor u b)))))) = _
    rw [fifth]
    simp only [map_mul, map_neg, map_natCast, map_pow, map_add, map_ofNat, r, D]
    field_simp
    ring

private def word (e : Fin 20 → Fin 3 → ZMod 7) (u : Fin 20 → K) :=
  ∏ a, ∏ b, factor (u a) (b.val+1) ^ (e a b).val

private theorem reduce_word (e : Fin 20 → Fin 3 → ZMod 7) (u : Fin 20 → K) :
    reduce K (word e u) = ∏ a, ∏ b, residueFactor (u a) (b.val+1) ^ (e a b).val := by
  simp only [word, factor, weight, map_prod, map_pow, map_sub, map_one, map_add, map_mul]
  rfl

private theorem row_ne (e : Fin 20 → Fin 3 → ZMod 7) {u : Fin 20 → K}
    (hu : ∀ a, u a ≠ 1) (a : Fin 20) :
    constantCoeff (∏ b, factor (u a) (b.val+1) ^ (e a b).val) ≠ 0 := by
  rw [map_prod]
  apply prod_ne_zero_iff.mpr
  intro b _
  rw [map_pow, coeff_factor]
  exact pow_ne_zero _ (sub_ne_zero.mpr (hu a).symm)

private theorem word_ne (e : Fin 20 → Fin 3 → ZMod 7) {u : Fin 20 → K}
    (hu : ∀ a, u a ≠ 1) : constantCoeff (word e u) ≠ 0 := by
  rw [word, map_prod]
  exact prod_ne_zero_iff.mpr fun a _ => row_ne e hu a

variable [Algebra (ZMod 7) K]

private theorem word_moment (e : Fin 20 → Fin 3 → ZMod 7) {u : Fin 20 → K}
    (hu : ∀ a, u a ≠ 1) {m : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5) :
    moment m (word e u) =
      ∑ a, ∑ b, algebraMap (ZMod 7) K (e a b) * ((b.val+1 : ℕ) : K)^m * D m (u a) := by
  rw [word, moment_prod m _ (row_ne e hu)]
  apply sum_congr rfl
  intro a _
  have ne (b : Fin 3) : constantCoeff (factor (u a) (b.val+1)) ≠ 0 := by
    rw [coeff_factor]
    exact sub_ne_zero.mpr (hu a).symm
  rw [moment_prod m _ (fun b => by rw [map_pow]; exact pow_ne_zero _ (ne b))]
  apply sum_congr rfl
  intro b _
  rw [moment_pow m _ (ne b), factor_moment (hu a) _ hm, ←mul_assoc,
    ← map_natCast (algebraMap (ZMod 7) K), ZMod.natCast_zmod_val]

/-- Clearing the denominators of a seventh power gives three linear
equations in its exponents. The root can be arbitrary in the quotient. -/
theorem equations {z : K} (hz : IsPrimitiveRoot z 41) (e : Fin 20 → Fin 3 → ZMod 7)
    {y : Truncated K}
    (h : (∏ a, ∏ b, residueFactor (z^(a.val+1)) (b.val+1) ^ (e a b).val) =
      y^7 * ∏ a, ∏ b, residueFactor ((z^(a.val+1))⁻¹) (b.val+1) ^ (e a b).val)
    (m : ℕ) (hm : m = 1 ∨ m = 3 ∨ m = 5) :
    ∑ a, ∑ b, algebraMap (ZMod 7) K (e a b) * ((b.val+1 : ℕ) : K)^m *
      (D m (z^(a.val+1)) - D m ((z^(a.val+1))⁻¹)) = 0 := by
  let u := fun a : Fin 20 => z^(a.val+1)
  let v := fun a => (u a)⁻¹
  have hu (a : Fin 20) : u a ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have hv (a : Fin 20) : v a ≠ 1 := mt inv_eq_one.mp (hu a)
  have eq : reduce K (word e u) = y^7 * reduce K (word e v) := by
    rw [reduce_word, reduce_word]
    exact h
  have same := same_moment _ _ (word_ne e hu) (word_ne e hv) eq (by omega : m ≤ 5)
  rw [word_moment e hu hm, word_moment e hv hm] at same
  simp only [mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr same

/-- These sixty unit classes are independent modulo seventh powers. -/
theorem independent {z : K} (hz : IsPrimitiveRoot z 41) (e : Fin 20 → Fin 3 → ZMod 7)
    {y : Truncated K}
    (h : (∏ a, ∏ b, residueFactor (z^(a.val+1)) (b.val+1) ^ (e a b).val) =
      y^7 * ∏ a, ∏ b, residueFactor ((z^(a.val+1))⁻¹) (b.val+1) ^ (e a b).val) :
    e = 0 :=
  FortyOneLocalMatrix.independent hz e (equations hz e h)

#print axioms sixth_zero
#print axioms scalar_injective
#print axioms equations
#print axioms independent

end
end Proofs.Beal.FortyOneDerivatives
