module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-! # Finite verification of the centered exponential coefficients

At a nontrivial seventh root w = 7^i mod 29, the uncentered sequence
u is characterized by (1−w exp(t))u = −w exp(t) through degree 17.
The packed table subtracts 1/2 from the constant coefficient.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitExponential
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

def packed : ℕ :=
  1051771140688725950318225656326275427575556603323274024177203060158686568639711814079082156066214389357464549780693834452438068013220294806078264004579761732632149832596472601586414009

def base (i n : ℕ) : ℕ := packed / 29^(18*(i%7)+n) % 29

def uncentered (i n : ℕ) : ZMod 29 :=
  (base i n : ZMod 29) + if n=0 then 1/2 else 0

def equation (w : ZMod 29) (u : ℕ → ZMod 29) (n : ℕ) : Prop :=
  u n - w * ((List.range (n+1)).map fun k => u (n-k) / (Nat.factorial k:ZMod 29)).sum =
    -w / (Nat.factorial n:ZMod 29)

instance (w : ZMod 29) (u : ℕ → ZMod 29) (n : ℕ) : Decidable (equation w u n) := by
  unfold equation
  infer_instance

theorem recurrence : ∀ i : Fin 6, ∀ n : Fin 18,
    equation (7^(i.val+1)) (uncentered (i.val+1)) n.val := by decide +kernel

theorem unique {w : ZMod 29} (nw : w ≠ 1) {u v : ℕ → ZMod 29}
    (hu : ∀ n, n < 18 → equation w u n) (hv : ∀ n, n < 18 → equation w v n)
    (n : ℕ) (hn : n < 18) : u n = v n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    unfold equation at hu hv
    have h := (hu n hn).trans (hv n hn).symm
    rw [List.range_succ_eq_map, List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
      Nat.sub_zero,Nat.factorial_zero,Nat.cast_one,div_one,div_one] at h
    have aux : ((List.map Nat.succ (List.range n)).map fun k =>
        u (n-k)/(Nat.factorial k:ZMod 29)) =
        ((List.map Nat.succ (List.range n)).map fun k =>
        v (n-k)/(Nat.factorial k:ZMod 29)) := by
      refine List.map_congr_left fun i hi => ?_
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      have hlt := List.mem_range.mp hj
      rw [ih (n-j.succ) (by omega) (by omega)]
    rw [aux] at h
    apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm nw))
    linear_combination h

#print axioms recurrence
#print axioms unique
end Proofs.Beal.VariableSplitUnitExponential
