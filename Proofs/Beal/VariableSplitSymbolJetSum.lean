module

public import Proofs.Beal.VariableSplitSymbolJetFirst
public import Proofs.Beal.VariableSplitSymbolJetDeep
import Mathlib.Tactic

/-! # The alternating correction on the deep disk

Reverse one of the two sums in the determinant. In the resulting
weighted convolution each factor from the deep principal unit has
a factor p, so its partner is needed only modulo p.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetSum
open VariableSplitSymbolJetWedge VariableSplitSymbolJetFirst
  VariableSplitSymbolJetBound VariableSplitSymbolJetDeep
  VariableSplitSymbolTorsionLift VariableSplitFiltrationCancel
open VariableSplitSymbolCorrected (up_sub up_zero)
noncomputable section
set_option maxHeartbeats 1100000

variable {p h m N : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
  {u v : ℕ → ZMod (p^2)} {P Y : Polynomial (ZMod p)}

theorem reindex (m : ℕ) (a b : ℕ → A) :
    core m a b = ∑ k ∈ Finset.Ico 2 (m-1), ((m:A)-2*k)*a k*b (m-k) := by
  let s := Finset.Ico 2 (m-1)
  have flip (k : ℕ) (hk : k∈s) : m-k∈s := by
    simp only [s,Finset.mem_Ico] at *
    omega
  let g (k : ℕ) := (↑(m-k:ℕ):A) * (b k*a (m-k))
  have e : (∑ k∈s,g (m-k))=∑ k∈s,g k := by
    apply Finset.sum_bij (fun i _ => m-i) flip
    · intro i hi j hj h
      simp only [s,Finset.mem_Ico] at *
      omega
    · intro i hi
      exact ⟨m-i,flip i hi,by have := Finset.mem_Ico.mp hi;omega⟩
    · exact fun _ _ => rfl
  unfold core det
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  change _ - ∑ k ∈ s, g k = _
  rw [←e,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have := Finset.mem_Ico.mp hk
  unfold g
  rw [show m-(m-k)=k by omega,Nat.cast_sub (by omega : k≤m)]
  ring

theorem sum_up (s : Finset ℕ) (f : ℕ → ZMod p) :
    up (∑ i∈s, f i)=∑ i∈s, up (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,up_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,up_add,ih]

theorem mul_up (a : ZMod (p^2)) (b : ZMod p) : a * up b = up (red a * b) := by
  rw [mul_comm,up_mul,mul_comm b]

theorem correction (m : ℕ) (u v : ℕ → ZMod (p^2))
    (hu : ∀ k, 2≤k → k≤m → red (u k)=P.coeff k)
    (hv : ∀ k, 2≤k → k≤m → v k=up (Y.coeff (k-1))) :
    core m u v = up (paired P Y (m-1)) := by
  rw [reindex,paired_eq,direct,sum_up]
  apply Finset.sum_congr rfl
  intro k hk
  have h := Finset.mem_Ico.mp hk
  rw [hv _ (by omega) (by omega),mul_up,map_mul,map_sub,map_natCast,map_mul,map_ofNat,
    map_natCast,hu _ h.1 (by omega),row,Nat.cast_sub (by omega : 1≤m),Nat.cast_one,
    sub_add_cancel,show m-k-1=m-1-k by omega]

theorem assemble (j : Window p h m N) (i : ℕ) {d t : ZMod (p^2)}
    (e : 2*t=2*(m:ZMod (p^2))*d - core m u v + 2*((↑(p+i:ℕ):ZMod (p^2))*v m))
    (b : 2*d=up (base P Y m))
    (hu : ∀ k, 2≤k → k≤m → red (u k)=P.coeff k)
    (hv : ∀ k, 2≤k → k≤m → v k=up (Y.coeff (k-1))) :
    ∃ z : ZMod p, t=up z ∧ 2*z=twice_base P Y i (m-1) := by
  have := j.low
  have w : 2*t = up (twice_base P Y i (m-1)) := by
    rw [e,mul_comm 2 (m:ZMod (p^2)),mul_assoc,b,correction m u v hu hv,
      hv m (by omega) le_rfl,mul_up,mul_up,mul_up,map_natCast,map_natCast,map_ofNat,
      ←up_sub,←up_add,twice_base,Nat.cast_sub (by omega : 1≤m),Nat.cast_one,sub_add_cancel,
      base,mul_assoc 2]
  have ne : (2:ZMod p)≠0 := by
    have a := congrArg red (twice j)
    rw [map_mul,map_ofNat,map_one] at a
    exact left_ne_zero_of_mul_eq_one a
  have rt := congrArg red w
  rw [map_mul,map_ofNat,VariableSplitSymbolCorrected.red_up] at rt
  obtain ⟨z,hz⟩ := up_of_red ((mul_eq_zero.mp rt).resolve_left ne)
  refine ⟨z,hz.symm,up_injective ?_⟩
  rw [two_mul,up_add,hz,←two_mul,w]

#print axioms correction
#print axioms assemble
end
end Proofs.Beal.VariableSplitSymbolJetSum
