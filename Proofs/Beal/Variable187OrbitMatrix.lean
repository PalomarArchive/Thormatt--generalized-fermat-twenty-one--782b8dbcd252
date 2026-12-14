module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! # A cyclic certificate for the real circular units of conductor 187

At 1871 the eleventh-power character takes its values in the group generated
by 1024^17. The logarithms of the 80 units form a cyclic matrix.
One vector, rotated through the orbit, recovers each coefficient minus the
average of all coefficients. The kernel consists exactly of the constant vectors.
-/

@[expose] public section
namespace Proofs.Beal.Variable187OrbitMatrix

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
private instance : Fact (Nat.Prime 1871) := ⟨by norm_num⟩

def exponent (i : ZMod 80) : ℕ := ((3 : ZMod 187)^i.val).val

/-- Evaluate the real unit at the split root 1024. -/
def residue (i : ZMod 80) : ZMod 1871 :=
  let x := (1024 : ZMod 1871) ^ exponent i
  (1-x)*(1-x⁻¹)

def mu : ZMod 1871 := (1024 : ZMod 1871)^17

def decode (x : ZMod 1871) : ZMod 11 :=
  if x = 1 then 0 else if x = mu then 1 else if x = mu^2 then 2 else
  if x = mu^3 then 3 else if x = mu^4 then 4 else if x = mu^5 then 5 else
  if x = mu^6 then 6 else if x = mu^7 then 7 else if x = mu^8 then 8 else
  if x = mu^9 then 9 else 10

/-- Discrete logarithm of the 170th power, on nonzero residues. -/
def log11 (x : ZMod 1871) : ZMod 11 := decode (x^170)

theorem log_spec {x : ZMod 1871} (hx : x ≠ 0) :
    ((1024 : ZMod 1871)^17)^(log11 x).val = x^170 := by
  have root : IsPrimitiveRoot mu 11 := isPrimitiveRoot_of_mem_nthRootsFinset
    (by decide) ((Polynomial.mem_nthRootsFinset (by decide) 1).mpr (by decide)) (by decide)
  have hp : (x^170)^11 = 1 := by rw [← pow_mul]; exact ZMod.pow_card_sub_one_eq_one hx
  obtain ⟨i,hi,h⟩ := root.eq_pow_of_pow_eq_one hp
  change mu ^ (decode (x^170)).val = _
  rw [← h]
  exact (show ∀ k : Fin 11, mu ^ (decode (mu^k.val)).val = mu^k.val by decide +kernel) ⟨i,hi⟩

theorem log_mul {x y : ZMod 1871} (hx : x ≠ 0) (hy : y ≠ 0) :
    log11 (x*y) = log11 x + log11 y := by
  change decode ((x*y)^170) = _
  rw [mul_pow, ← log_spec hx, ← log_spec hy]
  exact (show ∀ i j : ZMod 11, decode (mu^i.val*mu^j.val) = i+j by decide +kernel) _ _

theorem log_pow {x : ZMod 1871} (hx : x ≠ 0) (n : ℕ) :
    log11 (x^n) = (n : ZMod 11) * log11 x := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; decide
  | succ n ih => rw [pow_succ, log_mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

theorem log_prod {ι : Type*} [Fintype ι] (f : ι → ZMod 1871) (hf : ∀ i, f i ≠ 0) :
    log11 (∏ i, f i) = ∑ i, log11 (f i) := by
  classical
  suffices ∀ s : Finset ι, log11 (∏ i ∈ s, f i) = ∑ i ∈ s, log11 (f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; decide
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      log_mul (hf _) (Finset.prod_ne_zero_iff.mpr (fun k _ => hf k)), ih]

-- Base-eleven digits indexed from the least significant digit.
private def row (i : ZMod 80) : ZMod 11 :=
  ((39739696579619293507188157124508998211568910538844894154785037700899703026962385454
      / 11^i.val % 11 : ℕ) : ZMod 11)

private def dual (i : ZMod 80) : ZMod 11 :=
  ((17890845862902837952280397813426899016338589734967177540703324231280665761939027549
      / 11^i.val % 11 : ℕ) : ZMod 11)

private theorem row_spec : ∀ i, log11 (residue i) = row i := by decide +kernel

private theorem dual_spec : ∀ d : ZMod 80,
    ∑ j, row (d+j) * dual j = (if d = 0 then 1 else 0) - 4 := by decide +kernel

private theorem shifted (i k : ZMod 80) :
    ∑ j, row (i+j) * dual (j+k) = (if i = k then 1 else 0) - 4 := by
  have eq := dual_spec (i-k)
  simp only [sub_eq_zero] at eq
  rw [← eq]
  apply Fintype.sum_equiv (Equiv.addRight k)
  intro j
  change row (i+j) * dual (j+k) = row (i-k+(j+k)) * dual (j+k)
  rw [show i-k+(j+k) = i+j by abel]

/-- Summing against a translated dual vector recovers one coordinate modulo
the constant vector. Thus the 80 logarithms have at least rank 79. -/
theorem constant_of_kernel (e : ZMod 80 → ZMod 11)
    (h : ∀ j, ∑ i, e i * log11 (residue (i+j)) = 0) : ∀ i, e i = e 0 := by
  simp_rw [row_spec] at h
  have recover (k : ZMod 80) : e k = (∑ i, e i) * 4 := by
    apply sub_eq_zero.mp
    calc
      _ = ∑ i, e i * ((if i = k then 1 else 0) - 4) := by
        simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = ∑ i, e i * (∑ j, row (i+j) * dual (j+k)) := by simp_rw [shifted]
      _ = ∑ j, (∑ i, e i * row (i+j)) * dual (j+k) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp [h]
  exact fun i => (recover i).trans (recover 0).symm

theorem kernel_iff (e : ZMod 80 → ZMod 11) :
    (∀ j, ∑ i, e i * log11 (residue (i+j)) = 0) ↔ ∀ i, e i = e 0 := by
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

end Proofs.Beal.Variable187OrbitMatrix
