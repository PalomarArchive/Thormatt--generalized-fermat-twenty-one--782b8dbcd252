module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! # A cyclic certificate for the real circular units of conductor 203

At 2437 the 29th-power character takes its values in the group generated
by 12^7. The logarithms of the 84 corrected units form a cyclic matrix.
One vector, rotated through the orbit, recovers each coefficient minus the
average of all coefficients. The kernel consists exactly of the constant vectors.
The literal generator is in `attempts/beal/rescue/conductor/wild5/seven/global/second/classes/units/search.py`.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203OrbitMatrix

set_option maxRecDepth 18000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1500
private instance : Fact (Nat.Prime 2437) := ⟨by norm_num⟩

def exponent (i : ZMod 84) : ℕ := ((31 : ZMod 203)^i.val).val

/-- Evaluate the corrected real unit at the split root 12. -/
def residue (i : ZMod 84) : ZMod 2437 :=
  let x := (12 : ZMod 2437) ^ exponent i
  (1-x)*(1+x^7)^2*(1+x^29+x^58)*((1-x⁻¹)*(1+(x⁻¹)^7)^2*(1+(x⁻¹)^29+(x⁻¹)^58))

def mu : ZMod 2437 := (12 : ZMod 2437)^7

-- On the 29 possible inputs reduction modulo 75 is injective.
def decode (x : ZMod 2437) : ZMod 29 :=
  ((1961805052725929388492045282448282427519392876446715088700466216033638700571495090433204161619267979015962
      / 29^(x.val % 75) % 29 : ℕ) : ZMod 29)

/-- Discrete logarithm of the 84th power, on nonzero residues. -/
def log29 (x : ZMod 2437) : ZMod 29 := decode (x^84)

theorem log_spec {x : ZMod 2437} (hx : x ≠ 0) :
    ((12 : ZMod 2437)^7)^(log29 x).val = x^84 := by
  have root : IsPrimitiveRoot mu 29 := isPrimitiveRoot_of_mem_nthRootsFinset
    (by decide) ((Polynomial.mem_nthRootsFinset (by decide) 1).mpr (by decide)) (by decide)
  have hp : (x^84)^29 = 1 := by rw [← pow_mul]; exact ZMod.pow_card_sub_one_eq_one hx
  obtain ⟨i,hi,h⟩ := root.eq_pow_of_pow_eq_one hp
  change mu ^ (decode (x^84)).val = _
  rw [← h]
  exact (show ∀ k : Fin 29, mu ^ (decode (mu^k.val)).val = mu^k.val by decide +kernel) ⟨i,hi⟩

theorem log_mul {x y : ZMod 2437} (hx : x ≠ 0) (hy : y ≠ 0) :
    log29 (x*y) = log29 x + log29 y := by
  have root : IsPrimitiveRoot mu 29 := isPrimitiveRoot_of_mem_nthRootsFinset
    (by decide) ((Polynomial.mem_nthRootsFinset (by decide) 1).mpr (by decide)) (by decide)
  apply ZMod.val_injective 29
  apply root.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [ZMod.val_add,←pow_eq_pow_mod _ root.pow_eq_one,pow_add]
  unfold mu
  rw [log_spec (mul_ne_zero hx hy),log_spec hx,log_spec hy,mul_pow]

theorem log_pow {x : ZMod 2437} (hx : x ≠ 0) (n : ℕ) :
    log29 (x^n) = (n : ZMod 29) * log29 x := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; decide
  | succ n ih => rw [pow_succ, log_mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

theorem log_prod {ι : Type*} [Fintype ι] (f : ι → ZMod 2437) (hf : ∀ i, f i ≠ 0) :
    log29 (∏ i, f i) = ∑ i, log29 (f i) := by
  classical
  suffices ∀ s : Finset ι, log29 (∏ i ∈ s, f i) = ∑ i ∈ s, log29 (f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; decide
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      log_mul (hf _) (Finset.prod_ne_zero_iff.mpr (fun k _ => hf k)), ih]

-- Base-29 digits indexed from the least significant digit.
private def row (i : ZMod 84) : ZMod 29 :=
  ((211107294121034413643989295344440380557801073691469554863690584143765864756104918968537894391632026949340851244862938868192
      / 29^i.val % 29 : ℕ) : ZMod 29)

private def dual (i : ZMod 84) : ZMod 29 :=
  ((4172604173533285079395645923206349709628331759954316906534407150460693883767158463455735189153779091332537602062854261790
      / 29^i.val % 29 : ℕ) : ZMod 29)

private theorem row_spec : ∀ i, log29 (residue i) = row i := by decide +kernel

private theorem dual_spec : ∀ d : ZMod 84,
    ∑ j, row (d+j) * dual j = (if d = 0 then 1 else 0) - 19 := by decide +kernel

private theorem shifted (i k : ZMod 84) :
    ∑ j, row (i+j) * dual (j+k) = (if i = k then 1 else 0) - 19 := by
  have eq := dual_spec (i-k)
  simp only [sub_eq_zero] at eq
  rw [← eq]
  apply Fintype.sum_equiv (Equiv.addRight k)
  intro j
  change row (i+j) * dual (j+k) = row (i-k+(j+k)) * dual (j+k)
  rw [show i-k+(j+k) = i+j by abel]

/-- Summing against a translated dual vector recovers one coordinate modulo
the constant vector. Thus the 84 logarithms have at least rank 83. -/
theorem constant_of_kernel (e : ZMod 84 → ZMod 29)
    (h : ∀ j, ∑ i, e i * log29 (residue (i+j)) = 0) : ∀ i, e i = e 0 := by
  simp_rw [row_spec] at h
  have recover (k : ZMod 84) : e k = (∑ i, e i) * 19 := by
    apply sub_eq_zero.mp
    calc
      _ = ∑ i, e i * ((if i = k then 1 else 0) - 19) := by
        simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = ∑ i, e i * (∑ j, row (i+j) * dual (j+k)) := by simp_rw [shifted]
      _ = ∑ j, (∑ i, e i * row (i+j)) * dual (j+k) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp [h]
  exact fun i => (recover i).trans (recover 0).symm

theorem kernel_iff (e : ZMod 84 → ZMod 29) :
    (∀ j, ∑ i, e i * log29 (residue (i+j)) = 0) ↔ ∀ i, e i = e 0 := by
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

end Proofs.Beal.VariableR203OrbitMatrix
