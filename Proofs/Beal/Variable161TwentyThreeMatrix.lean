module

public import Proofs.Beal.Variable161OrbitMatrix
import Mathlib.Tactic

/-! # A cyclic certificate for the real circular units of conductor 161

At 1289 the twenty-third-power character takes its values in the group generated
by 256^7. The logarithms of the 66 units form a cyclic matrix.
One vector, rotated through the orbit, recovers each coefficient minus the
average of all coefficients (66⁻¹ = 15 modulo 23).
The kernel consists exactly of the constant vectors.
-/

@[expose] public section
namespace Proofs.Beal.Variable161TwentyThreeMatrix

open Variable161OrbitMatrix (exponent)

set_option maxRecDepth 15000
set_option maxHeartbeats 5500000
private instance : Fact (Nat.Prime 1289) := ⟨by norm_num⟩

/-- Evaluate the real unit at the split root 256. -/
def residue (i : ZMod 66) : ZMod 1289 :=
  let x := (256 : ZMod 1289) ^ exponent i
  (1-x)*(1-x⁻¹)

def mu : ZMod 1289 := (256 : ZMod 1289)^7

def decode (x : ZMod 1289) : ZMod 23 :=
  if x = 1 then 0 else if x = mu then 1 else if x = mu^2 then 2 else
  if x = mu^3 then 3 else if x = mu^4 then 4 else if x = mu^5 then 5 else
  if x = mu^6 then 6 else if x = mu^7 then 7 else if x = mu^8 then 8 else
  if x = mu^9 then 9 else if x = mu^10 then 10 else if x = mu^11 then 11 else
  if x = mu^12 then 12 else if x = mu^13 then 13 else if x = mu^14 then 14 else
  if x = mu^15 then 15 else if x = mu^16 then 16 else if x = mu^17 then 17 else
  if x = mu^18 then 18 else if x = mu^19 then 19 else if x = mu^20 then 20 else
  if x = mu^21 then 21 else 22

/-- Discrete logarithm of the 56th power, on nonzero residues. -/
def log23 (x : ZMod 1289) : ZMod 23 := decode (x^56)

theorem log_spec {x : ZMod 1289} (hx : x ≠ 0) :
    ((256 : ZMod 1289)^7)^(log23 x).val = x^56 := by
  have root : IsPrimitiveRoot mu 23 := isPrimitiveRoot_of_mem_nthRootsFinset
    (by decide) ((Polynomial.mem_nthRootsFinset (by decide) 1).mpr (by decide)) (by decide)
  have hp : (x^56)^23 = 1 := by rw [← pow_mul]; exact ZMod.pow_card_sub_one_eq_one hx
  obtain ⟨i,hi,h⟩ := root.eq_pow_of_pow_eq_one hp
  change mu ^ (decode (x^56)).val = _
  rw [← h]
  exact (show ∀ k : Fin 23, mu ^ (decode (mu^k.val)).val = mu^k.val by decide +kernel) ⟨i,hi⟩

theorem log_mul {x y : ZMod 1289} (hx : x ≠ 0) (hy : y ≠ 0) :
    log23 (x*y) = log23 x + log23 y := by
  change decode ((x*y)^56) = _
  rw [mul_pow, ← log_spec hx, ← log_spec hy]
  exact (show ∀ i j : ZMod 23, decode (mu^i.val*mu^j.val) = i+j by decide +kernel) _ _

theorem log_pow {x : ZMod 1289} (hx : x ≠ 0) (n : ℕ) :
    log23 (x^n) = (n : ZMod 23) * log23 x := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; decide
  | succ n ih => rw [pow_succ, log_mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

theorem log_prod {ι : Type*} [Fintype ι] (f : ι → ZMod 1289) (hf : ∀ i, f i ≠ 0) :
    log23 (∏ i, f i) = ∑ i, log23 (f i) := by
  classical
  suffices ∀ s : Finset ι, log23 (∏ i ∈ s, f i) = ∑ i ∈ s, log23 (f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; decide
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      log_mul (hf _) (Finset.prod_ne_zero_iff.mpr (fun k _ => hf k)), ih]

-- Base-twenty-three digits indexed from the least significant digit.
private def row (i : ZMod 66) : ZMod 23 :=
  ((468811760233183699524513087235815207259472611312005584849228852062871547037964190565066585
      / 23^i.val % 23 : ℕ) : ZMod 23)

private def dual (i : ZMod 66) : ZMod 23 :=
  ((14008784246697196025705987967879345572414802712501534624758855770669011677220440213916609
      / 23^i.val % 23 : ℕ) : ZMod 23)

private theorem row_spec : ∀ i, log23 (residue i) = row i := by decide +kernel

private theorem dual_spec : ∀ d : ZMod 66,
    ∑ j, row (d+j) * dual j = (if d = 0 then 1 else 0) - 15 := by decide +kernel

private theorem shifted (i k : ZMod 66) :
    ∑ j, row (i+j) * dual (j+k) = (if i = k then 1 else 0) - 15 := by
  have eq := dual_spec (i-k)
  simp only [sub_eq_zero] at eq
  rw [← eq]
  apply Fintype.sum_equiv (Equiv.addRight k)
  intro j
  change row (i+j) * dual (j+k) = row (i-k+(j+k)) * dual (j+k)
  rw [show i-k+(j+k) = i+j by abel]

/-- Summing against a translated dual vector recovers one coordinate modulo
the constant vector. Thus the 66 logarithms have rank at least 65. -/
theorem constant_of_kernel (e : ZMod 66 → ZMod 23)
    (h : ∀ j, ∑ i, e i * log23 (residue (i+j)) = 0) : ∀ i, e i = e 0 := by
  simp_rw [row_spec] at h
  have recover (k : ZMod 66) : e k = (∑ i, e i) * 15 := by
    apply sub_eq_zero.mp
    calc
      _ = ∑ i, e i * ((if i = k then 1 else 0) - 15) := by
        simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = ∑ i, e i * (∑ j, row (i+j) * dual (j+k)) := by simp_rw [shifted]
      _ = ∑ j, (∑ i, e i * row (i+j)) * dual (j+k) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp [h]
  exact fun i => (recover i).trans (recover 0).symm

theorem kernel_iff (e : ZMod 66 → ZMod 23) :
    (∀ j, ∑ i, e i * log23 (residue (i+j)) = 0) ↔ ∀ i, e i = e 0 := by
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

end Proofs.Beal.Variable161TwentyThreeMatrix
