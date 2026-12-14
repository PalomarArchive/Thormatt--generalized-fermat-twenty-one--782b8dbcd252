module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! # A cyclic certificate for the real circular units of conductor 611

At 1223 the thirteenth-power character takes its values in the group generated
by 25^47. The logarithms of the 276 corrected units form a cyclic matrix.
One vector, rotated through the orbit, recovers each coefficient minus the
average of all coefficients. The kernel consists exactly of the constant vectors.
The literal generator is in `attempts/beal/rescue/611/units/search.py`.
-/

@[expose] public section
namespace Proofs.Beal.Variable611OrbitMatrix

set_option maxRecDepth 18000
set_option maxHeartbeats 18000000
private instance : Fact (Nat.Prime 1223) := ⟨by decide⟩

def exponent (i : ZMod 276) : ℕ := ((475 : ZMod 611)^i.val).val

/-- Evaluate the corrected real unit at the split root 25. -/
def residue (i : ZMod 276) : ZMod 1223 :=
  let x := (25 : ZMod 1223) ^ exponent i
  (1-x)*(1+x^47+x^94)*((1-x⁻¹)*(1+(x⁻¹)^47+(x⁻¹)^94))

def mu : ZMod 1223 := (25 : ZMod 1223)^47

def decode (x : ZMod 1223) : ZMod 13 :=
  if x = 1 then 0 else if x = mu then 1 else if x = mu^2 then 2 else
  if x = mu^3 then 3 else if x = mu^4 then 4 else if x = mu^5 then 5 else
  if x = mu^6 then 6 else if x = mu^7 then 7 else if x = mu^8 then 8 else
  if x = mu^9 then 9 else if x = mu^10 then 10 else if x = mu^11 then 11 else 12

/-- Discrete logarithm of the 94th power, on nonzero residues. -/
def log13 (x : ZMod 1223) : ZMod 13 := decode (x^94)

theorem log_spec {x : ZMod 1223} (hx : x ≠ 0) :
    ((25 : ZMod 1223)^47)^(log13 x).val = x^94 := by
  have root : IsPrimitiveRoot mu 13 := isPrimitiveRoot_of_mem_nthRootsFinset
    (by decide) ((Polynomial.mem_nthRootsFinset (by decide) 1).mpr (by decide)) (by decide)
  have hp : (x^94)^13 = 1 := by rw [← pow_mul]; exact ZMod.pow_card_sub_one_eq_one hx
  obtain ⟨i,hi,h⟩ := root.eq_pow_of_pow_eq_one hp
  change mu ^ (decode (x^94)).val = _
  rw [← h]
  exact (show ∀ k : Fin 13, mu ^ (decode (mu^k.val)).val = mu^k.val by decide +kernel) ⟨i,hi⟩

theorem log_mul {x y : ZMod 1223} (hx : x ≠ 0) (hy : y ≠ 0) :
    log13 (x*y) = log13 x + log13 y := by
  change decode ((x*y)^94) = _
  rw [mul_pow, ← log_spec hx, ← log_spec hy]
  exact (show ∀ i j : ZMod 13, decode (mu^i.val*mu^j.val) = i+j by decide +kernel) _ _

theorem log_pow {x : ZMod 1223} (hx : x ≠ 0) (n : ℕ) :
    log13 (x^n) = (n : ZMod 13) * log13 x := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; decide
  | succ n ih => rw [pow_succ, log_mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

theorem log_prod {ι : Type*} [Fintype ι] (f : ι → ZMod 1223) (hf : ∀ i, f i ≠ 0) :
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
private def row (i : ZMod 276) : ZMod 13 :=
  ((11914728741767149636329380866286050961809847854451724658780238904704924967446179482836178960354512274676085338601312471472221258914055511813121680101966028332754471656894967628144899196289602651726930280157092471814787224427422952185583082502044231608292015753409765611448035685630175129975178927463394210411
      / 13^i.val % 13 : ℕ) : ZMod 13)

private def dual (i : ZMod 276) : ZMod 13 :=
  ((1873121729732350344019880297901103628792495295048108413708788680332248760829004838781951633549337218698326839708142119349300702442719557337577691723636141395302198461882757756004424684717178835220783638465297192156883987506214086305488158674007769279460636464021116926973705856655359102595469982685226706933
      / 13^i.val % 13 : ℕ) : ZMod 13)

private theorem row_spec : ∀ i, log13 (residue i) = row i := by decide +kernel

-- Separate the 76,176 products to limit the size of each kernel reduction.
private abbrev dualEq (d : ZMod 276) : Prop :=
  ∑ j, row (d+j) * dual j = (if d = 0 then 1 else 0) - 9

private abbrev block (k : ℕ) : Prop :=
  ∀ j : Fin 23, dualEq ((k*23 + j.val : ℕ) : ZMod 276)

private theorem block0 : block 0 := by decide +kernel
private theorem block1 : block 1 := by decide +kernel
private theorem block2 : block 2 := by decide +kernel
private theorem block3 : block 3 := by decide +kernel
private theorem block4 : block 4 := by decide +kernel
private theorem block5 : block 5 := by decide +kernel
private theorem block6 : block 6 := by decide +kernel
private theorem block7 : block 7 := by decide +kernel
private theorem block8 : block 8 := by decide +kernel
private theorem block9 : block 9 := by decide +kernel
private theorem block10 : block 10 := by decide +kernel
private theorem block11 : block 11 := by decide +kernel

private theorem dual_spec (d : ZMod 276) :
    ∑ j, row (d+j) * dual j = (if d = 0 then 1 else 0) - 9 := by
  have all (i : Fin 12) : block i.val := by
    fin_cases i
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
    · exact block11

  have lt := d.val_lt
  have eq := all ⟨d.val / 23, by omega⟩ ⟨d.val % 23, by omega⟩
  change dualEq ((d.val / 23 * 23 + d.val % 23 : ℕ) : ZMod 276) at eq
  rw [show d.val / 23 * 23 + d.val % 23 = d.val by omega, ZMod.natCast_zmod_val] at eq
  exact eq

private theorem shifted (i k : ZMod 276) :
    ∑ j, row (i+j) * dual (j+k) = (if i = k then 1 else 0) - 9 := by
  have eq := dual_spec (i-k)
  simp only [sub_eq_zero] at eq
  rw [← eq]
  apply Fintype.sum_equiv (Equiv.addRight k)
  intro j
  change row (i+j) * dual (j+k) = row (i-k+(j+k)) * dual (j+k)
  rw [show i-k+(j+k) = i+j by abel]

/-- Summing against a translated dual vector recovers one coordinate modulo
the constant vector. Thus the 276 logarithms have at least rank 275. -/
theorem constant_of_kernel (e : ZMod 276 → ZMod 13)
    (h : ∀ j, ∑ i, e i * log13 (residue (i+j)) = 0) : ∀ i, e i = e 0 := by
  simp_rw [row_spec] at h
  have recover (k : ZMod 276) : e k = (∑ i, e i) * 9 := by
    apply sub_eq_zero.mp
    calc
      _ = ∑ i, e i * ((if i = k then 1 else 0) - 9) := by
        simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = ∑ i, e i * (∑ j, row (i+j) * dual (j+k)) := by simp_rw [shifted]
      _ = ∑ j, (∑ i, e i * row (i+j)) * dual (j+k) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp [h]
  exact fun i => (recover i).trans (recover 0).symm

theorem kernel_iff (e : ZMod 276 → ZMod 13) :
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

end Proofs.Beal.Variable611OrbitMatrix
