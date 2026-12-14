module

public import Proofs.Beal.VariableSplitFiltrationProduct
import Mathlib.Tactic

/-! # The cyclic product on the deep disk

The linear term is determined one degree more accurately than the
other positive-degree coefficients below p. All degrees at least p
are automatically harmless at valuation greater than one.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationEstimate
open Polynomial VariableSplitSymbolProduct VariableSplitFiltrationInertia
  VariableSplitFiltrationProduct
noncomputable section
set_option maxHeartbeats 1000000

variable {L : Type*} [Field L] {p : ℕ} {ξ π x α : L} {v : AddValuation L (WithTop ℚ)}

theorem uniform_pow (h : v π=1) (n : ℕ) : v (π^n)=(n:WithTop ℚ) := by
  simp [v.map_pow,h]

theorem prime_value (h : v π=1) (ram : π^(p-1)= -(p:L)) :
    v (p:L)=((p-1:ℕ):WithTop ℚ) := by
  rw [←v.map_neg,←ram,uniform_pow h]

theorem deep_power (h : 1<v x) {k : ℕ} (hk : 0<k) : (k:WithTop ℚ)<v (x^k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k=0
    · simpa [e] using h
    rw [pow_succ,v.map_mul,Nat.cast_succ]
    exact WithTop.add_lt_add (ih (by omega)) h

theorem deep_term (h : 1<v x) {k : ℕ} (hk : 0<k) {d : ℕ} (m : (d:WithTop ℚ)≤v α)
    (le : p≤d+k) : (p:WithTop ℚ) < v (α*x^k) := by
  rw [v.map_mul]
  have l : (p:WithTop ℚ)≤(d:WithTop ℚ)+(k:WithTop ℚ) := by exact_mod_cast le
  have q : (d:WithTop ℚ)+(k:WithTop ℚ) < (d:WithTop ℚ)+v (x^k) :=
    WithTop.add_lt_add_left (by simp) (deep_power h hk)
  exact l.trans_lt (q.trans_le (add_le_add_left m _))

variable [Infinite L] [Fact p.Prime]

theorem first (prim : IsPrimitiveRoot ξ p) (h : v π=1)
    (ram : π^(p-1)= -(p:L)) (hz : v (ξ-1)=1) (delta : 2≤v (ξ-1-π)) :
    ((p-1:ℕ):WithTop ℚ)≤v ((cyclic p ξ).coeff 1+π^(p-2)) := by
  have hp := (Fact.out : p.Prime).two_le
  have e : (ξ-1)*((cyclic p ξ).coeff 1+π^(p-2)) = (ξ-1-π)*π^(p-2) := by
    have r : π*π^(p-2)= -(p:L) := by
      rw [←pow_succ',show p-2+1=p-1 by omega,ram]
    rw [mul_add,linear prim,sub_mul (ξ-1) π,r]
    ring
  have t := congrArg v e
  rw [v.map_mul,v.map_mul,hz,uniform_pow h] at t
  apply (WithTop.add_le_add_iff_left (show (1:WithTop ℚ)≠⊤ by simp)).mp
  rw [t]
  exact le_trans (show (1:WithTop ℚ)+↑(p-1:ℕ) ≤ 2+↑(p-2:ℕ) by norm_cast;omega)
    (add_le_add_left delta _)

theorem approximation (prim : IsPrimitiveRoot ξ p) (h : v π=1)
    (ram : π^(p-1)= -(p:L)) (hz : v (ξ-1)=1) (delta : 2≤v (ξ-1-π))
    (ha : 1<v α) :
    (p:WithTop ℚ) < v (G p ξ α - (1+π^(p-2)*α)) := by
  have hp := (Fact.out : p.Prime).two_le
  have neg : 1<v (-α) := by rwa [v.map_neg]
  have z := unit (show 0<v (ξ-1) by rw [hz];exact zero_lt_one)
  let F : L[X] := cyclic p ξ - (1-C (π^(p-2))*X)
  have ev : F.eval (-α) = G p ξ α - (1+π^(p-2)*α) := by
    simp [F,cyclic_eval]
  rw [←ev,eval_eq_sum_range]
  apply v.map_lt_sum (by simp)
  intro k _
  by_cases e : k=0
  · subst k
    simp [F,cyclic_zero]
  by_cases k1 : k=1
  · subst k
    have a : F.coeff 1=(cyclic p ξ).coeff 1+π^(p-2) := by
      unfold F
      rw [coeff_sub,coeff_sub,coeff_C_mul,coeff_X,coeff_one]
      simp
    rw [a]
    exact deep_term neg (by decide) (first prim h ram hz delta) (by omega)
  have eq : F.coeff k=(cyclic p ξ).coeff k := by
    unfold F
    rw [coeff_sub,coeff_sub,coeff_C_mul,coeff_X,coeff_one]
    simp [e,Ne.symm k1]
  rw [eq]
  by_cases kp : k<p
  · exact deep_term neg (by omega)
      (lower prim hz (prime_value h ram) (by omega) kp) (by omega)
  exact deep_term (d:=0) neg (by omega) (by simpa using integral p z k) (by omega)

theorem beyond (prim : IsPrimitiveRoot ξ p) (h : v π=1)
    (ram : π^(p-1)= -(p:L)) (hz : v (ξ-1)=1) (delta : 2≤v (ξ-1-π))
    (ha : 2≤v α) : (p:WithTop ℚ) ≤ v (G p ξ α - 1) := by
  have hp := (Fact.out : p.Prime).two_le
  have e := approximation prim h ram hz delta (show 1<v α from (by norm_num : (1:WithTop ℚ)<2).trans_le ha)
  rw [show G p ξ α-1=G p ξ α-(1+π^(p-2)*α)+π^(p-2)*α by ring]
  apply v.map_le_add e.le
  rw [v.map_mul,uniform_pow h]
  exact le_trans (show (p:WithTop ℚ)≤↑(p-2:ℕ)+2 by norm_cast;omega)
    (add_le_add_right ha _)

#print axioms approximation
#print axioms beyond
end
end Proofs.Beal.VariableSplitFiltrationEstimate
