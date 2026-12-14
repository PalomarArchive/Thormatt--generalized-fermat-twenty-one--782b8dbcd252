module

public import Proofs.Beal.VariableSplitFiltrationReduce
import Mathlib.Tactic

/-! # Removing one complete ramification block

At depth at least h = p − 1, all h initial coefficients are divisible by
p. Divide them by p and subtract the tail. Evaluating the resulting
polynomial multiplies its value by p⁻¹ since π^h = −p.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationBlock
open Polynomial VariableSplitFiltrationTop VariableSplitFiltrationReduce
noncomputable section
set_option maxHeartbeats 960000

variable {K : Type*} [Field K] {p n : ℕ} {P : Place K p} {F : ℤ[X]}

def tail (h : ℕ) (F : ℤ[X]) := (Polynomial.divX^[h]) F

def head (h : ℕ) (F : ℤ[X]) := ∑ i ∈ Finset.range h, C (F.coeff i)*X^i

def initial (p : ℕ) (F : ℤ[X]) :=
  ∑ i ∈ Finset.range (p-1), C (F.coeff i / (p:ℤ))*X^i

def step (p : ℕ) (F : ℤ[X]) := initial p F - tail (p-1) F

theorem coeff_tail (h k : ℕ) (F : ℤ[X]) :
    (tail h F).coeff k = F.coeff (k+h) := by
  induction h generalizing F with
  | zero => simp [tail]
  | succ h ih =>
    rw [show tail (h+1) F=tail h F.divX from Function.iterate_succ_apply ..,
      ih,coeff_divX,Nat.add_assoc]

theorem coeff_head (h k : ℕ) (F : ℤ[X]) :
    (head h F).coeff k = if k<h then F.coeff k else 0 := by
  simp [head]

theorem coeff_step (p k : ℕ) (F : ℤ[X]) (hk : k<p-1) :
    (step p F).coeff k = F.coeff k / (p:ℤ) - F.coeff (k+(p-1)) := by
  rw [step,coeff_sub,coeff_tail]
  simp [initial,hk]

theorem split (h : ℕ) (F : ℤ[X]) : F=head h F + X^h * tail h F := by
  ext k
  rw [coeff_add,coeff_X_pow_mul',coeff_head,coeff_tail]
  by_cases hk : k<h
  · simp [hk,not_le.mpr hk]
  · simp [hk,le_of_not_gt hk,Nat.sub_add_cancel (le_of_not_gt hk)]

theorem ev_step (ram : P.π^(p-1)= -(p:K)) (h : Near P (ev P F) (p-1)) :
    ev P F=(p:K)*ev P (step p F) := by
  have eq : head (p-1) F = C (p:ℤ) * initial p F := by
    rw [initial,Finset.mul_sum,head]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [←mul_assoc,←map_mul,Int.mul_ediv_cancel' (coeff_dvd ram h le_rfl (Finset.mem_range.mp hi))]
  conv_lhs => rw [split (p-1) F]
  rw [eq,map_add,map_mul,map_mul,map_pow,ev_C,Int.cast_natCast,ev_X,ram,step,map_sub]
  ring

theorem step_near (ram : P.π^(p-1)= -(p:K)) (h : Near P (ev P F) (p-1+n)) :
    Near P (ev P (step p F)) n := by
  have e := ev_step ram (h.lower (Nat.le_add_right ..))
  rw [Near,e,P.v.map_mul,prime_depth ram,Nat.cast_add,
    WithTop.add_le_add_iff_left (show ((p-1:ℕ):WithTop ℤ) ≠ ⊤ by simp)] at h
  exact h

#print axioms step_near
end
end Proofs.Beal.VariableSplitFiltrationBlock
