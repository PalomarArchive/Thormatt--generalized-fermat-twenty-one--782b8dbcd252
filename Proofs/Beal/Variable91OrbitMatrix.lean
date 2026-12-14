module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! # A split-prime certificate for the real circular units of conductor 91

At 23297 the seventh-power character takes its values in the group generated
by 1135^13. The logarithms of the 36 corrected units form a group matrix.
One vector, rotated through the orbit, recovers each coefficient minus the
sum of all coefficients. The kernel consists exactly of the constant vectors.
-/

@[expose] public section
namespace Proofs.Beal.Variable91OrbitMatrix

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
private instance : Fact (Nat.Prime 23297) := ⟨by norm_num⟩

abbrev H := ZMod 12 × ZMod 3

/-- The generators are (2,1) and (1,2) modulo (13,7), respectively. -/
def exponent (i : H) : ℕ := ((15 : ZMod 91)^i.1.val * 79^i.2.val).val

/-- Evaluate the corrected real unit at the split root 1135. -/
def residue (i : H) : ZMod 23297 :=
  let x := (1135 : ZMod 23297) ^ exponent i
  (1-x)*(1-x⁻¹)*(1+x^13)*(1+(x⁻¹)^13)

def mu : ZMod 23297 := (1135 : ZMod 23297)^13

def decode (x : ZMod 23297) : ZMod 7 :=
  if x = 1 then 0 else if x = mu then 1 else if x = mu^2 then 2 else
  if x = mu^3 then 3 else if x = mu^4 then 4 else if x = mu^5 then 5 else 6

/-- Discrete logarithm of the 3328th power, on nonzero residues. -/
def log7 (x : ZMod 23297) : ZMod 7 := decode (x^3328)

theorem log_spec {x : ZMod 23297} (hx : x ≠ 0) :
    ((1135 : ZMod 23297)^13)^(log7 x).val = x^3328 := by
  have root : IsPrimitiveRoot mu 7 := isPrimitiveRoot_of_mem_nthRootsFinset
    (by decide) ((Polynomial.mem_nthRootsFinset (by decide) 1).mpr (by decide)) (by decide)
  have hp : (x^3328)^7 = 1 := by rw [← pow_mul]; exact ZMod.pow_card_sub_one_eq_one hx
  obtain ⟨i,hi,h⟩ := root.eq_pow_of_pow_eq_one hp
  change mu ^ (decode (x^3328)).val = _
  rw [← h]
  exact (show ∀ k : Fin 7, mu ^ (decode (mu^k.val)).val = mu^k.val by decide +kernel) ⟨i,hi⟩

theorem log_mul {x y : ZMod 23297} (hx : x ≠ 0) (hy : y ≠ 0) :
    log7 (x*y) = log7 x + log7 y := by
  change decode ((x*y)^3328) = _
  rw [mul_pow, ← log_spec hx, ← log_spec hy]
  exact (show ∀ i j : ZMod 7, decode (mu^i.val*mu^j.val) = i+j by decide +kernel) _ _

theorem log_pow {x : ZMod 23297} (hx : x ≠ 0) (n : ℕ) :
    log7 (x^n) = (n : ZMod 7) * log7 x := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; decide
  | succ n ih => rw [pow_succ, log_mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

theorem log_prod {ι : Type*} [Fintype ι] (f : ι → ZMod 23297) (hf : ∀ i, f i ≠ 0) :
    log7 (∏ i, f i) = ∑ i, log7 (f i) := by
  classical
  suffices ∀ s : Finset ι, log7 (∏ i ∈ s, f i) = ∑ i ∈ s, log7 (f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; decide
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      log_mul (hf _) (Finset.prod_ne_zero_iff.mpr (fun k _ => hf k)), ih]

-- Base-seven digits indexed from the least significant digit.
private def row (i : H) : ZMod 7 :=
  ((880779984817608141915097324011 / 7^(3*i.1.val+i.2.val) % 7 : ℕ) : ZMod 7)

private def dual (i : H) : ZMod 7 :=
  ((66621628562207078848115602808 / 7^(3*i.1.val+i.2.val) % 7 : ℕ) : ZMod 7)

private theorem row_spec : ∀ i, log7 (residue i) = row i := by decide +kernel

private theorem dual_spec : ∀ d : H,
    ∑ j, row (d+j) * dual j = (if d = 0 then 1 else 0) - 1 := by decide +kernel

private theorem shifted (i k : H) :
    ∑ j, row (i+j) * dual (j+k) = (if i = k then 1 else 0) - 1 := by
  have eq := dual_spec (i-k)
  simp only [sub_eq_zero] at eq
  rw [← eq]
  apply Fintype.sum_equiv (Equiv.addRight k)
  intro j
  change row (i+j) * dual (j+k) = row (i-k+(j+k)) * dual (j+k)
  rw [show i-k+(j+k) = i+j by abel]

/-- Summing against a translated dual vector recovers one coordinate modulo
the constant vector. Thus the 36 logarithms have at least rank 35. -/
theorem constant_of_kernel (e : H → ZMod 7)
    (h : ∀ j, ∑ i, e i * log7 (residue (i+j)) = 0) : ∀ i, e i = e 0 := by
  simp_rw [row_spec] at h
  have recover (k : H) : e k = ∑ i, e i := by
    apply sub_eq_zero.mp
    calc
      _ = ∑ i, e i * ((if i = k then 1 else 0) - 1) := by
        simp [mul_sub, Finset.sum_sub_distrib]
      _ = ∑ i, e i * (∑ j, row (i+j) * dual (j+k)) := by simp_rw [shifted]
      _ = ∑ j, (∑ i, e i * row (i+j)) * dual (j+k) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp [h]
  exact fun i => (recover i).trans (recover 0).symm

theorem kernel_iff (e : H → ZMod 7) :
    (∀ j, ∑ i, e i * log7 (residue (i+j)) = 0) ↔ ∀ i, e i = e 0 := by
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

end Proofs.Beal.Variable91OrbitMatrix
