module

public import Proofs.Beal.Variable755Kernel
import Mathlib.Tactic

/-! # Projection onto the four words at 151

The classes of 1, 2, 4 represent the three orbits modulo sign. The
offset of each index records the number of multiplications by 65 from
its representative. Jord increases by three at every step.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Projection
open VariableMatrix VariableUnits Variable755KernelData Variable755Kernel
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

private def offset (j : I) : ℕ :=
  5945944725586095233584872400996153711265664663409304805083699779142979324506584202709775194426504906300
    / 25^j.val % 25

private def start (j : I) : R :=
  if K1 j = 1 then 2 else if K2 j = 1 then 1 else 4

private theorem reps : ∀ j : I,
    (start j = 1 ∧ K1 j = 0 ∧ K2 j = 1 ∧ Jord j = 3 + 3 * offset j) ∨
    (start j = 2 ∧ K1 j = 1 ∧ K2 j = 0 ∧ Jord j = 4 + 3 * offset j) ∨
    (start j = 4 ∧ K1 j = 0 ∧ K2 j = 0 ∧ Jord j = 3 * offset j) := by
  decide +kernel

private theorem indexed : ∀ j : I,
    65 ^ offset j * start j = index j ∨ 65 ^ offset j * start j = -index j := by
  decide +kernel

private theorem ramp (X : R → F) (s : F) (hs : ∀ i : R, i ≠ 0 → X (65*i) - X i = s)
    (x : R) (hx : x ≠ 0) (k : ℕ) : X (65^k*x) = X x + k*s := by
  have nonzero (n : ℕ) : (65:R)^n*x ≠ 0 := by
    have step : ∀ i : R, i ≠ 0 → 65*i ≠ 0 := by decide +kernel
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ',mul_assoc]; exact step _ ih
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,sub_eq_iff_eq_add.mp (hs _ (nonzero k)),ih,Nat.cast_add,Nat.cast_one]
    ring

theorem coordinates (e : Word 151 5) (r : F) (h : Equations e r) :
    ∃ a b d t : F, e = comb a b d t ∧ row delta e r 1 = a + d + 3*t := by
  obtain ⟨s,hs⟩ := differences e r h
  let X := row delta e r
  let t := 2*s
  let a := X 4
  let b := X 2 - a - 4*t
  let d := X 1 - a - 3*t
  have slope : s = 3*t := by
    rw [show t = 2*s from rfl,←mul_assoc,show (3:F)*2=1 by decide,one_mul]
  refine ⟨a,b,d,t,?_,?_⟩
  · funext j
    have hn : ∀ i : I, start i ≠ 0 := by decide +kernel
    have val : e j = X (start j) + (offset j:F)*s := by
      rw [←ramp X s hs _ (hn j)]
      rcases indexed j with hi|hi
      · rw [hi]; exact (row_index _ _ _).symm
      · rw [hi]
        exact (row_index e r j).symm.trans
          (even_row delta e r (by decide +kernel) (index j)).symm
    rw [val,slope,comb]
    rcases reps j with ⟨v,u,w,k⟩|⟨v,u,w,k⟩|⟨v,u,w,k⟩ <;>
      rw [v,u,w,k] <;> dsimp only [a,b,d] <;> ring
  · change X 1 = _
    dsimp only [d]
    ring

theorem projected_sum (a b d t : F) : (∑ j, comb a b d t j) = -(a + d + 3*t) := by
  have s1 : ∑ j, K1 j = 0 := by decide +kernel
  have s2 : ∑ j, K2 j = -1 := by decide +kernel
  have sj : ∑ j, Jord j = -3 := by decide +kernel
  have sc : (Fintype.card I : F) = -1 := by decide +kernel
  simp only [comb,Finset.sum_add_distrib,←Finset.mul_sum,s1,s2,sj,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,sc]
  ring

#print axioms coordinates
#print axioms projected_sum
end
end Proofs.Beal.Variable755Projection
