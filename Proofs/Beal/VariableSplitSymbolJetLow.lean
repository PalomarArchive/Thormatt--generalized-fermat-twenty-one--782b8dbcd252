module

public import Proofs.Beal.VariableSplitSymbolJetLog
import Mathlib.Tactic

/-! # First and p-th logarithmic derivatives

The truncated geometric sum for the reciprocal of a unit leaves
only the last summand in degree p modulo p. The earlier summands
are exact derivatives with p-integral primitives.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetLow
open VariableSplitSymbolJets VariableSplitSymbolJetBound VariableSplitSymbolJetLog
  PowerSeries
noncomputable section
set_option maxHeartbeats 1000000

variable {p h m N : ℕ} [Fact p.Prime] {a f u : S}

theorem plain_pow (s : Bound p 0 N 0 u) (k : ℕ) : Bound p 0 N 0 (u^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    simpa using (Bound.integer (p:=p) (h:=0) (N:=N) 1)
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul s

omit [Fact p.Prime] in
theorem power (k n : ℕ) (u : S) :
    coeff n (u^k*D u) * (↑(k+1:ℕ):ℚ) = coeff n (u^(k+1)) * n := by
  have t : D (u^(k+1)) = C (↑(k+1:ℕ):ℚ) * (u^k * D u) := by
    rw [D,derivative_pow,Nat.add_sub_cancel,map_natCast,D]
    ring
  rw [←coeff_D,t,coeff_C_mul,mul_comm]

private theorem step (s : Bound p 0 N 0 u) (le : p ≤ N) (k : ℕ) (hk : k+1<p) :
    At p 1 (coeff p (u^k*D u)) := by
  apply recover (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hk)
  rw [power]
  exact ((plain_pow s (k+1)).plain p le).mul At.prime

private theorem iterate (s : Bound p 0 N 0 u) (le : p ≤ N)
    (eq : (1-u)*D f = -D u) (n : ℕ) (hn : n < p) :
    At p 1 (coeff p (D f) - coeff p (u^n*D f)) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul,sub_self]
    exact At.zero
  | succ n ih =>
    have e : u^(n+1)*D f = u^n*D f + u^n*D u := by
      rw [pow_succ,mul_assoc,←mul_add]
      congr 1
      rw [sub_mul,one_mul] at eq
      linear_combination -eq
    rw [e,map_add,←sub_sub]
    exact (ih (by omega)).sub (step s le n hn)

omit [Fact p.Prime] in
private theorem leading (z : constantCoeff u = 0) (eq : (1-u)*D f = -D u)
    (h : ℕ) : coeff (h+1) (u^h*D f) = -(coeff 1 u)^(h+1) ∧ coeff 1 f = -coeff 1 u := by
  have ef : coeff 1 f = -coeff 1 u := by
    have t := congrArg (coeff 1) eq
    rw [coeff_one_mul,←coeff_zero_eq_constantCoeff_apply (D f),coeff_D,Nat.cast_zero,
      mul_zero,mul_zero,zero_add,map_sub,map_one,z,sub_zero,mul_one,map_neg,coeff_D,coeff_D,
      Nat.cast_one,mul_one,mul_one] at t
    exact t
  refine ⟨?_,ef⟩
  obtain ⟨v,hv⟩ := X_dvd_iff.mpr z
  rw [hv,mul_pow,mul_assoc,Nat.add_comm h,coeff_X_pow_mul,coeff_one_mul,
    ←coeff_zero_eq_constantCoeff_apply (D f),coeff_D,Nat.cast_zero,mul_zero,mul_zero,
    zero_add,coeff_D,Nat.cast_one,mul_one,map_pow,ef,hv,coeff_one_mul,coeff_one_X,
    one_mul,constantCoeff_X,mul_zero,add_zero,pow_add,pow_one]
  ring

/-- The pole in degree p, before applying Frobenius in the residue field. -/
theorem pole (j : Window p h m N) (x : Logs p h N a f) :
    At p 1 (coeff p (D f) + (-coeff 1 f)^p) := by
  let u := 1-C (constantCoeff a)⁻¹*a
  have z : constantCoeff u = 0 := by
    rw [show u = _ from rfl,map_sub,map_one,map_mul,constantCoeff_C,inv_mul_cancel₀ x.ne,sub_self]
  have s : Bound p 0 N 0 u := by
    exact (show Bound p 0 N 0 1 by simpa using
      (Bound.integer (p:=p) (h:=0) (N:=N) 1)).sub ((Bound.const x.inverse).mul x.integral)
  have eq : (1-u)*D f = -D u := by
    unfold u
    rw [sub_sub_cancel,mul_assoc,x.deriv,D_sub,D_mul,
      show D 1 = 0 by rw [D,derivative_one,mul_zero],
      show D (C _) = 0 by rw [D,derivative_C,mul_zero]]
    ring
  have b := iterate s (by have := j.cutoff; have := j.ram; have := j.low; omega) eq h
    (by have := j.ram;omega)
  obtain ⟨e,d⟩ := leading z eq h
  rw [j.ram] at e
  rw [e,sub_neg_eq_add] at b
  rw [d,neg_neg]
  exact b

#print axioms pole
end
end Proofs.Beal.VariableSplitSymbolJetLow
