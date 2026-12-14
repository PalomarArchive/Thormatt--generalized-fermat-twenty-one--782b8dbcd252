module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! # A split-prime certificate for the real circular units of conductor 221

At 15913 the thirteenth-power character takes its values in the group generated
by 6849^17. The logarithms of the 96 corrected units form a group matrix.
One vector, rotated through the orbit, recovers each coefficient minus eight
times the sum of all coefficients. Eight is the inverse of 96 modulo 13.
The kernel consists exactly of the constant vectors.

The split-prime search is in `attempts/beal/conductor221/orbit/search.py`.
-/

@[expose] public section
namespace Proofs.Beal.Variable221OrbitMatrix

set_option maxRecDepth 10000
set_option maxHeartbeats 9000000
private instance : Fact (Nat.Prime 15913) := ⟨by norm_num⟩

abbrev H := ZMod 48 × ZMod 2

/-- The generators are (3,2) and (13,8) modulo (17,13), respectively. -/
def exponent (i : H) : ℕ := ((54 : ZMod 221)^i.1.val * 47^i.2.val).val

/-- Evaluate the corrected real unit at the split root 6849. -/
def residue (i : H) : ZMod 15913 :=
  let x := (6849 : ZMod 15913) ^ exponent i
  (1-x)*(1+x^13+x^26)*(1+x^17) * ((1-x⁻¹)*(1+(x⁻¹)^13+(x⁻¹)^26)*(1+(x⁻¹)^17))

def mu : ZMod 15913 := (6849 : ZMod 15913)^17

def decode (x : ZMod 15913) : ZMod 13 :=
  if x = 1 then 0 else if x = mu then 1 else if x = mu^2 then 2 else
  if x = mu^3 then 3 else if x = mu^4 then 4 else if x = mu^5 then 5 else
  if x = mu^6 then 6 else if x = mu^7 then 7 else if x = mu^8 then 8 else
  if x = mu^9 then 9 else if x = mu^10 then 10 else if x = mu^11 then 11 else 12

/-- Discrete logarithm of the 1224th power, on nonzero residues. -/
def log13 (x : ZMod 15913) : ZMod 13 := decode (x^1224)

theorem log_spec {x : ZMod 15913} (hx : x ≠ 0) :
    ((6849 : ZMod 15913)^17)^(log13 x).val = x^1224 := by
  have root : IsPrimitiveRoot mu 13 := isPrimitiveRoot_of_mem_nthRootsFinset
    (by decide) ((Polynomial.mem_nthRootsFinset (by decide) 1).mpr (by decide)) (by decide)
  have hp : (x^1224)^13 = 1 := by rw [← pow_mul]; exact ZMod.pow_card_sub_one_eq_one hx
  obtain ⟨i,hi,h⟩ := root.eq_pow_of_pow_eq_one hp
  change mu ^ (decode (x^1224)).val = _
  rw [← h]
  exact (show ∀ k : Fin 13, mu ^ (decode (mu^k.val)).val = mu^k.val by decide +kernel) ⟨i,hi⟩

theorem log_mul {x y : ZMod 15913} (hx : x ≠ 0) (hy : y ≠ 0) :
    log13 (x*y) = log13 x + log13 y := by
  change decode ((x*y)^1224) = _
  rw [mul_pow, ← log_spec hx, ← log_spec hy]
  exact (show ∀ i j : ZMod 13, decode (mu^i.val*mu^j.val) = i+j by decide +kernel) _ _

theorem log_pow {x : ZMod 15913} (hx : x ≠ 0) (n : ℕ) :
    log13 (x^n) = (n : ZMod 13) * log13 x := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; decide
  | succ n ih => rw [pow_succ, log_mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

theorem log_prod {ι : Type*} [Fintype ι] (f : ι → ZMod 15913) (hf : ∀ i, f i ≠ 0) :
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
private def row (i : H) : ZMod 13 :=
  ((59530785173298134711296208065300963156215767143625887827147013852728969351201159698848488520036925164546862 / 13^(2*i.1.val+i.2.val) % 13 : ℕ) : ZMod 13)

private def dual (i : H) : ZMod 13 :=
  ((4113650829112819456304748839928313026139254460079215215119223063237081539387334562670893316306767145270162 / 13^(2*i.1.val+i.2.val) % 13 : ℕ) : ZMod 13)

private theorem row_spec : ∀ i, log13 (residue i) = row i := by decide +kernel

private theorem dual_spec : ∀ d : H,
    ∑ j, row (d+j) * dual j = (if d = 0 then 1 else 0) - 8 := by decide +kernel

private theorem shifted (i k : H) :
    ∑ j, row (i+j) * dual (j+k) = (if i = k then 1 else 0) - 8 := by
  have eq := dual_spec (i-k)
  simp only [sub_eq_zero] at eq
  rw [← eq]
  apply Fintype.sum_equiv (Equiv.addRight k)
  intro j
  change row (i+j) * dual (j+k) = row (i-k+(j+k)) * dual (j+k)
  rw [show i-k+(j+k) = i+j by abel]

/-- Summing against a translated dual vector recovers one coordinate modulo
the constant vector. Thus the 96 logarithms have at least rank 95. -/
theorem constant_of_kernel (e : H → ZMod 13)
    (h : ∀ j, ∑ i, e i * log13 (residue (i+j)) = 0) : ∀ i, e i = e 0 := by
  simp_rw [row_spec] at h
  have recover (k : H) : e k = ∑ i, e i * 8 := by
    apply sub_eq_zero.mp
    calc
      _ = ∑ i, e i * ((if i = k then 1 else 0) - 8) := by
        simp [mul_sub, Finset.sum_sub_distrib]
      _ = ∑ i, e i * (∑ j, row (i+j) * dual (j+k)) := by simp_rw [shifted]
      _ = ∑ j, (∑ i, e i * row (i+j)) * dual (j+k) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp [h]
  exact fun i => (recover i).trans (recover 0).symm

theorem kernel_iff (e : H → ZMod 13) :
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

end Proofs.Beal.Variable221OrbitMatrix
