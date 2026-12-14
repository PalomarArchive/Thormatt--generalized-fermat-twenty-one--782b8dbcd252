module

public import Proofs.Beal.Variable1379Kernel
import Mathlib.Tactic

/-! # Quadratic coefficients on the 98-cycle of two

Constant second differences give a quadratic in the discrete logarithm
modulo sign. The two nonconstant basis words are the values of −1−n
and n²+3n+2 at that logarithm.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Projection
open VariableMatrix VariableUnits Variable1379KernelData Variable1379Kernel
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

private def offset (j : I) : ℕ :=
  14068445508313203493770227951777808500890909651187078346354453620039374055328611499875721601944961367054537095284332911555071206509796519792184217958248276944209815705796721953682986577172294679
    / 98^j.val % 98

private theorem reps : ∀ j : I,
    (2 ^ offset j = index j ∨ 2 ^ offset j = -index j) ∧
    K1 j = -1 - (offset j:F) ∧ Jord j = (offset j:F)^2 + 3 * (offset j:F) + 2 := by
  decide +kernel

private theorem quadratic (X : R → F) (s : F)
    (hs : ∀ i : R, i ≠ 0 → X (4*i) - 2 * X (2*i) + X i = s) :
    ∃ a b t : F, ∀ n : ℕ, X (2^n) =
      a + b * (-1 - (n:F)) + t * ((n:F)^2 + 3*n + 2) := by
  have nz (n : ℕ) : (2:R)^n ≠ 0 := by
    have step : ∀ i : R, i ≠ 0 → 2*i ≠ 0 := by decide +kernel
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ']; exact step _ ih
  let t := 4*s
  let b := X 1 - X 2 + 4*t
  let a := X 1 + b - 2*t
  let Y (n : ℕ) := a + b * (-1 - (n:F)) + t * ((n:F)^2 + 3*n + 2)
  have slope : s = 2*t := by
    rw [show t = 4*s from rfl,←mul_assoc,show (2:F)*4=1 by decide,one_mul]
  have same (n : ℕ) : X (2^n) = Y n ∧ X (2^(n+1)) = Y (n+1) := by
    induction n with
    | zero =>
      constructor <;> simp only [Y,a,b,pow_zero,Nat.cast_zero,zero_add,pow_one,Nat.cast_one] <;> ring
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have step := hs _ (nz n)
      have four : (2:R)^(n+1+1) = 4*2^n := by
        rw [pow_succ',pow_succ',←mul_assoc,show (2:R)*2=4 by decide]
      rw [←four,←pow_succ',ih.1,ih.2,slope] at step
      simp only [Y,Nat.cast_add,Nat.cast_one] at step ⊢
      linear_combination step
  exact ⟨a,b,t,fun n => (same n).1⟩

theorem coordinates (e : Word 197 7) (r : F) (h : Equations e r) :
    ∃ a b t : F, e = comb a b t ∧ row delta e r 1 = a - b + 2*t := by
  obtain ⟨s,hs⟩ := differences e r h
  obtain ⟨a,b,t,f⟩ := quadratic (row delta e r) s hs
  refine ⟨a,b,t,?_,?_⟩
  · funext j
    obtain ⟨eq,hk,hj⟩ := reps j
    rw [comb,hk,hj,←f]
    rcases eq with hi|hi
    · rw [hi,row_index]
    · rw [hi,even_row delta e r (by decide +kernel),row_index]
  · have eq := f 0
    rw [pow_zero,Nat.cast_zero] at eq
    rw [eq]
    ring

theorem projected_sum (a b t : F) : (∑ j, comb a b t j) = -(a - b + 2*t) := by
  have s1 : ∑ j, K1 j = 1 := by decide +kernel
  have sj : ∑ j, Jord j = -2 := by decide +kernel
  have sc : (Fintype.card I : F) = -1 := by decide +kernel
  simp only [comb,Finset.sum_add_distrib,←Finset.mul_sum,s1,sj,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,sc]
  ring

#print axioms coordinates
#print axioms projected_sum
end
end Proofs.Beal.Variable1379Projection
