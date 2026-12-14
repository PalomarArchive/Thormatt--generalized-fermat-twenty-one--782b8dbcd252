module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Proofs.Beal.VariableOrbit
import Mathlib.Tactic

/-! # All logarithmic derivatives of the relative factors

Before truncating modulo X^(q−1), put w = u (1+X)^b. Multiplication of
the logarithmic derivative of 1−w by 1−w^q leaves a finite geometric sum.
In characteristic q the operator (1+X) d/dX kills 1−w^q. Its iterates
therefore give a single finite sum for every observable derivative order.
-/

@[expose] public section
namespace Proofs.Beal.VariableLocalMatrix

open PowerSeries Finset VariableOrbit
open scoped PowerSeries
noncomputable section

variable {K : Type*} [Field K] {p q : ℕ}

abbrev modulus (q : ℕ) (K : Type*) [Field K] := Ideal.span {(X : K⟦X⟧)^(q-1)}
abbrev Truncated (q : ℕ) (K : Type*) [Field K] := K⟦X⟧ ⧸ modulus q K
abbrev reduce (q : ℕ) (K : Type*) [Field K] : K⟦X⟧ →+* Truncated q K :=
  Ideal.Quotient.mk (modulus q K)
abbrev T (q : ℕ) (K : Type*) [Field K] : Truncated q K := reduce q K X
abbrev scalar (q : ℕ) : K →+* Truncated q K := (reduce q K).comp C

theorem nilpotent (q : ℕ) (K : Type*) [Field K] : T q K ^ (q-1) = 0 := by
  rw [T, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem scalar_injective [hq : Fact q.Prime] :
    Function.Injective (scalar q : K →+* Truncated q K) := by
  intro a b eq
  have h : X^(q-1) ∣ C a - C b := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp eq)
  have hq1 := hq.out.one_lt
  have hz := X_dvd_iff.mp ((dvd_pow_self _ (by omega : q-1 ≠ 0)).trans h)
  simpa [sub_eq_zero] using hz

instance [Fact q.Prime] [CharP K q] : CharP (Truncated q K) q :=
  charP_of_injective_ringHom scalar_injective q

def residueFactor (q : ℕ) (u : K) (b : ℕ) := 1 - scalar q u * (1 + T q K)^b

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

private theorem same_moment [CharP K q] (f g : K⟦X⟧)
    (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0)
    {y : Truncated q K} (h : reduce q K f = y^q * reduce q K g) {m : ℕ}
    (pos : 0 < m) (hm : m+2 ≤ q) : moment m f = moment m g := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
  change reduce q K f = (reduce q K w)^q * reduce q K g at h
  rw [←map_pow, ←map_mul] at h
  have hq : X^(q-1) ∣ f - w^q*g := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have hd : X^m ∣ delta (f - w^q*g) - (f - w^q*g)*logD g :=
    dvd_sub (delta_prec ((pow_dvd_pow _ (by omega : m+1 ≤ q-1)).trans hq))
      (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega : m ≤ q-1)).trans hq) _)
  have zero : (q : K⟦X⟧) = 0 := by
    rw [← map_natCast (C : K →+* K⟦X⟧), CharP.cast_eq_zero K q, map_zero]
  have eq : delta (f - w^q*g) - (f - w^q*g)*logD g = f * (logD f - logD g) := by
    rw [delta_sub, delta_mul, delta_pow, zero, ←mul_logD f hf, ←mul_logD g hg]
    ring
  rw [eq] at hd
  have div : X^m ∣ logD f - logD g := by
    have h' := dvd_mul_of_dvd_right hd f⁻¹
    rwa [←mul_assoc, PowerSeries.inv_mul_cancel _ hf, one_mul] at h'
  have van := atZero_vanish (n:=m-1) ((pow_dvd_pow _ (by omega : m-1+1 ≤ m)).trans div)
  have add := atZero_add (m-1) (logD f - logD g) (logD g)
  rw [sub_add_cancel, van, zero_add] at add
  exact add

private def weight (u : K) (b : ℕ) : K⟦X⟧ := C u * (1+X)^b
private def factor (u : K) (b : ℕ) := 1 - weight u b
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

private theorem atZero_mul (n : ℕ) (g : K⟦X⟧) (hg : delta g = 0) (f : K⟦X⟧) :
    atZero n (g*f) = constantCoeff g * atZero n f := by
  induction n generalizing f with
  | zero => exact map_mul constantCoeff g f
  | succ n ih => rw [atZero, delta_mul, hg, zero_mul, zero_add, ih, atZero]

private theorem atZero_sum (n : ℕ) (f : ℕ → K⟦X⟧) (s : Finset ℕ) :
    atZero n (∑ i ∈ s, f i) = ∑ i ∈ s, atZero n (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    have h := atZero_add n (0 : K⟦X⟧) 0
    simpa using h.symm
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, atZero_add, ih]

private theorem atZero_weight (n b : ℕ) (u : K) :
    atZero n (weight u b) = (b:K)^n * u := by
  induction n with
  | zero => simp [atZero, weight]
  | succ n ih =>
    rw [atZero, delta_weight, atZero_mul n _ (delta_nat b), ih, map_natCast, pow_succ']
    ring

/-- The mth logarithmic derivative, with unit exponent b = 1. -/
def D (q m : ℕ) (u : K) :=
  -(∑ k ∈ range q, ((k+1 : ℕ) : K)^(m-1) * u^(k+1)) / (1-u^q)

private theorem factor_moment [CharP K q] {u : K} (hu : u ≠ 1) (huq : u^q ≠ 1)
    (b : ℕ) {m : ℕ} (hm : 0 < m) :
    moment m (factor u b) = (b:K)^m * D q m u := by
  let w := weight u b
  have eq : (1-w^q) * logD (factor u b) = -(b:K⟦X⟧) * ∑ k ∈ range q, w^(k+1) := by
    have unit : constantCoeff (factor u b) ≠ 0 := by
      rw [coeff_factor]; exact sub_ne_zero.mpr hu.symm
    have h : (1-w) * logD (factor u b) = -(b * w) :=
      (mul_logD _ unit).trans (delta_factor u b)
    rw [← geom_sum_mul_neg, mul_assoc, h]
    simp_rw [pow_succ]
    rw [← sum_mul]
    ring
  have kill : delta (1-w^q) = 0 := by
    rw [delta_sub, delta_one, delta_pow, ← map_natCast (C : K →+* K⟦X⟧),
      CharP.cast_eq_zero K q, map_zero, zero_mul, zero_mul, sub_zero]
  have weight_pow (k : ℕ) : w^k = weight (u^k) (b*k) := by
    simp [w, weight, mul_pow, pow_mul]
  have h := congrArg (atZero (m-1)) eq
  rw [atZero_mul _ _ kill, atZero_mul _ _ (by rw [delta_neg,delta_nat,neg_zero]),
    atZero_sum] at h
  have cc : constantCoeff w = u := by simp [w, weight]
  rw [map_sub, map_one, map_pow, cc] at h
  simp only [map_neg, map_natCast, weight_pow,
    atZero_weight, Nat.cast_mul, mul_pow, mul_assoc, ← mul_sum] at h
  rw [moment, D, ← mul_div_assoc, eq_div_iff (sub_ne_zero.mpr huq.symm), mul_comm, h]
  conv_rhs => lhs; rw [show m = (m-1)+1 by omega, pow_succ']
  ring
private def word (e : Grid p q → ZMod q) (u : Fin (p/2) → K) :=
  ∏ i, factor (u i.1) (i.2.val+1) ^ (e i).val

def product (e : Grid p q → ZMod q) (u : Fin (p/2) → K) :=
  ∏ i, residueFactor q (u i.1) (i.2.val+1) ^ (e i).val

private theorem reduce_word (e : Grid p q → ZMod q) (u : Fin (p/2) → K) :
    reduce q K (word e u) = product e u := by
  simp only [word, product, residueFactor, factor, weight, map_prod, map_pow, map_sub,
    map_one, map_add, map_mul]
  rfl

private theorem word_ne (e : Grid p q → ZMod q) {u : Fin (p/2) → K}
    (hu : ∀ a, u a ≠ 1) : constantCoeff (word e u) ≠ 0 := by
  rw [word, map_prod]
  apply prod_ne_zero_iff.mpr
  intro i _
  rw [map_pow, coeff_factor]
  exact pow_ne_zero _ (sub_ne_zero.mpr (hu i.1).symm)

variable [Fact q.Prime] [Algebra (ZMod q) K] [CharP K q]

private theorem word_moment (e : Grid p q → ZMod q) {u : Fin (p/2) → K}
    (hu : ∀ a, u a ≠ 1) (huq : ∀ a, u a ^ q ≠ 1) {m : ℕ} (hm : 0 < m) :
    moment m (word e u) =
      ∑ i, algebraMap (ZMod q) K (e i) * ((i.2.val+1 : ℕ) : K)^m * D q m (u i.1) := by
  have ne (i : Grid p q) : constantCoeff (factor (u i.1) (i.2.val+1)) ≠ 0 := by
    rw [coeff_factor]
    exact sub_ne_zero.mpr (hu i.1).symm
  rw [word, moment_prod m _ (fun i => by rw [map_pow]; exact pow_ne_zero _ (ne i))]
  apply sum_congr rfl
  intro i _
  rw [moment_pow m _ (ne i), factor_moment (hu i.1) (huq i.1) _ hm, ←mul_assoc,
    ← map_natCast (algebraMap (ZMod q) K), ZMod.natCast_zmod_val]

def row (z : K) (e : Grid p q → ZMod q) (m : ℕ) : K :=
  ∑ i, algebraMap (ZMod q) K (e i) * ((i.2.val+1 : ℕ) : K)^m *
    (D q m (z^(i.1.val+1)) - D q m ((z^(i.1.val+1))⁻¹))

/-- A finite rank test on the residue-field rows. -/
def FullRank (p q : ℕ) [Fact q.Prime] [Algebra (ZMod q) K] (z : K) : Prop :=
  ∀ e : Grid p q → ZMod q, (∀ m : ℕ, Odd m → m+2 ≤ q → row z e m = 0) → e = 0

/-- Every order below q−1 gives a linear relation on the exponents. -/
theorem equations {z : K} (hz : IsPrimitiveRoot z p) (cop : q.Coprime p)
    (e : Grid p q → ZMod q) {y : Truncated q K}
    (h : product e (fun a => z^(a.val+1)) =
      y^q * product e (fun a => (z^(a.val+1))⁻¹))
    {m : ℕ} (pos : 0 < m) (hm : m+2 ≤ q) : row z e m = 0 := by
  let u := fun a : Fin (p/2) => z^(a.val+1)
  let v := fun a => (u a)⁻¹
  have hu (a : Fin (p/2)) : u a ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have hv (a : Fin (p/2)) : v a ≠ 1 := mt inv_eq_one.mp (hu a)
  have huq (a : Fin (p/2)) : u a ^ q ≠ 1 := by
    rw [show u a = z^(a.val+1) from rfl, pow_right_comm]
    exact (hz.pow_of_coprime q cop).pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have hvq (a : Fin (p/2)) : v a ^ q ≠ 1 := by
    rw [show v a = (u a)⁻¹ from rfl, inv_pow]
    exact mt inv_eq_one.mp (huq a)
  have eq : reduce q K (word e u) = y^q * reduce q K (word e v) := by
    rw [reduce_word, reduce_word]
    exact h
  have same := same_moment _ _ (word_ne e hu) (word_ne e hv) eq pos hm
  rw [word_moment e hu huq pos, word_moment e hv hvq pos] at same
  simp only [row, mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr same

theorem independent {z : K} (hz : IsPrimitiveRoot z p) (cop : q.Coprime p)
    (rank : FullRank p q z) (e : Grid p q → ZMod q) {y : Truncated q K}
    (h : product e (fun a => z^(a.val+1)) =
      y^q * product e (fun a => (z^(a.val+1))⁻¹)) : e = 0 := by
  apply rank e
  intro m odd hm
  exact equations hz cop e h (by obtain ⟨a,ha⟩ := odd; omega) hm

#print axioms scalar_injective
#print axioms nilpotent
#print axioms equations
#print axioms independent

end
end Proofs.Beal.VariableLocalMatrix
