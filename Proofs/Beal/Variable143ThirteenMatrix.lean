module

public import Proofs.Beal.Variable143OrbitMatrix
import Mathlib.Tactic

/-! # A cyclic certificate for the real circular units of conductor 143

At 2003 the thirteenth-power character takes its values in the group generated
by 360^11. The logarithms of the 60 units form a cyclic matrix.
One vector, rotated through the orbit, recovers each coefficient minus the
average of all coefficients (60⁻¹ = 5 modulo 13).
The kernel consists exactly of the constant vectors.
-/

@[expose] public section
namespace Proofs.Beal.Variable143ThirteenMatrix

open Variable143OrbitMatrix (exponent)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
private instance : Fact (Nat.Prime 2003) := ⟨by decide⟩

/-- Evaluate the real unit at the split root 360. -/
def residue (i : ZMod 60) : ZMod 2003 :=
  let x := (360 : ZMod 2003) ^ exponent i
  (1-x)*(1-x⁻¹)

def mu : ZMod 2003 := (360 : ZMod 2003)^11

def decode (x : ZMod 2003) : ZMod 13 :=
  if x = 1 then 0 else if x = mu then 1 else if x = mu^2 then 2 else
  if x = mu^3 then 3 else if x = mu^4 then 4 else if x = mu^5 then 5 else
  if x = mu^6 then 6 else if x = mu^7 then 7 else if x = mu^8 then 8 else
  if x = mu^9 then 9 else if x = mu^10 then 10 else if x = mu^11 then 11 else 12

/-- Discrete logarithm of the 154th power, on nonzero residues. -/
def log13 (x : ZMod 2003) : ZMod 13 := decode (x^154)

theorem log_spec {x : ZMod 2003} (hx : x ≠ 0) :
    ((360 : ZMod 2003)^11)^(log13 x).val = x^154 := by
  have root : IsPrimitiveRoot mu 13 := isPrimitiveRoot_of_mem_nthRootsFinset
    (by decide) ((Polynomial.mem_nthRootsFinset (by decide) 1).mpr (by decide)) (by decide)
  have hp : (x^154)^13 = 1 := by rw [← pow_mul]; exact ZMod.pow_card_sub_one_eq_one hx
  obtain ⟨i,hi,h⟩ := root.eq_pow_of_pow_eq_one hp
  change mu ^ (decode (x^154)).val = _
  rw [← h]
  exact (show ∀ k : Fin 13, mu ^ (decode (mu^k.val)).val = mu^k.val by decide +kernel) ⟨i,hi⟩

theorem log_mul {x y : ZMod 2003} (hx : x ≠ 0) (hy : y ≠ 0) :
    log13 (x*y) = log13 x + log13 y := by
  change decode ((x*y)^154) = _
  rw [mul_pow, ← log_spec hx, ← log_spec hy]
  exact (show ∀ i j : ZMod 13, decode (mu^i.val*mu^j.val) = i+j by decide +kernel) _ _

theorem log_pow {x : ZMod 2003} (hx : x ≠ 0) (n : ℕ) :
    log13 (x^n) = (n : ZMod 13) * log13 x := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; decide
  | succ n ih => rw [pow_succ, log_mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

theorem log_prod {ι : Type*} [Fintype ι] (f : ι → ZMod 2003) (hf : ∀ i, f i ≠ 0) :
    log13 (∏ i, f i) = ∑ i, log13 (f i) := by
  classical
  suffices ∀ s : Finset ι, log13 (∏ i ∈ s, f i) = ∑ i ∈ s, log13 (f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; decide
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      log_mul (hf _) (Finset.prod_ne_zero_iff.mpr (fun k _ => hf k)), ih]

-- Base-thirteen digits indexed from the least significant digit.
private def row (i : ZMod 60) : ZMod 13 :=
  ((2122422440926668462456806778362197785813630824449010798361245876499
      / 13^i.val % 13 : ℕ) : ZMod 13)

private def dual (i : ZMod 60) : ZMod 13 :=
  ((116291553462967713867012870591562358410182171541270369782647076209
      / 13^i.val % 13 : ℕ) : ZMod 13)

private theorem row_spec : ∀ i, log13 (residue i) = row i := by decide +kernel

private theorem dual_spec : ∀ d : ZMod 60,
    ∑ j, row (d+j) * dual j = (if d = 0 then 1 else 0) - 5 := by decide +kernel

private theorem shifted (i k : ZMod 60) :
    ∑ j, row (i+j) * dual (j+k) = (if i = k then 1 else 0) - 5 := by
  have eq := dual_spec (i-k)
  simp only [sub_eq_zero] at eq
  rw [← eq]
  apply Fintype.sum_equiv (Equiv.addRight k)
  intro j
  change row (i+j) * dual (j+k) = row (i-k+(j+k)) * dual (j+k)
  rw [show i-k+(j+k) = i+j by abel]

/-- Summing against a translated dual vector recovers one coordinate modulo
the constant vector. Thus the 60 logarithms have rank at least 59. -/
theorem constant_of_kernel (e : ZMod 60 → ZMod 13)
    (h : ∀ j, ∑ i, e i * log13 (residue (i+j)) = 0) : ∀ i, e i = e 0 := by
  simp_rw [row_spec] at h
  have recover (k : ZMod 60) : e k = (∑ i, e i) * 5 := by
    apply sub_eq_zero.mp
    calc
      _ = ∑ i, e i * ((if i = k then 1 else 0) - 5) := by
        simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = ∑ i, e i * (∑ j, row (i+j) * dual (j+k)) := by simp_rw [shifted]
      _ = ∑ j, (∑ i, e i * row (i+j)) * dual (j+k) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp [h]
  exact fun i => (recover i).trans (recover 0).symm

theorem kernel_iff (e : ZMod 60 → ZMod 13) :
    (∀ j, ∑ i, e i * log13 (residue (i+j)) = 0) ↔ ∀ i, e i = e 0 := by
  refine ⟨constant_of_kernel e, ?_⟩
  intro h j
  have hz : ∑ i, row i = 0 := by decide +kernel
  calc
    _ = ∑ i, e 0 * row (i+j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [h i, row_spec]
    _ = e 0 * ∑ i, row i := by
      rw [← Finset.mul_sum]
      exact congrArg (e 0 * ·) (Fintype.sum_equiv (Equiv.addRight j) _ _ (fun _ => rfl))
    _ = 0 := by rw [hz, mul_zero]

#print axioms log_spec
#print axioms log_prod
#print axioms constant_of_kernel
#print axioms kernel_iff

end Proofs.Beal.Variable143ThirteenMatrix
