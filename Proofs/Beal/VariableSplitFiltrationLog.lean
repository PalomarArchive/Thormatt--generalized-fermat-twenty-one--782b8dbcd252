module

public import Proofs.Beal.VariableSplitFiltrationExponential
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

/-! # Formal logarithm of the deep transfer

The residue-ring calculation takes place in the polynomial model of
the truncated local ring. All operations are performed below degree p.
The denominator-free carry contributes nothing after reduction.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationLog
open Polynomial VariableSplitFiltrationTransfer
noncomputable section
set_option maxHeartbeats 1000000

variable {p : ℕ} [Fact p.Prime]

/-- The negative logarithm of 1−T, with the zero term interpreted as 0. -/
def B (p : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  ∑ i ∈ Finset.range p, C ((i:ZMod p)⁻¹)*X^i

def logarithm (P : (ZMod p)[X]) := -((B p).comp (1-P))

theorem cast_ne {k : ℕ} (h : k<p) (ne : 0<k) : (k:ZMod p)≠0 := by
  intro e
  exact h.not_ge (Nat.le_of_dvd ne ((ZMod.natCast_eq_zero_iff _ _).mp e))

theorem factorial_unit {k : ℕ} (h : k<p) : (k.factorial:ZMod p)≠0 := by
  intro e
  have t := (Fact.out : p.Prime).coprime_factorial_of_lt h
  rw [Nat.Coprime,Nat.gcd_eq_left ((ZMod.natCast_eq_zero_iff _ _).mp e)] at t
  exact (Fact.out : p.Prime).ne_one t

theorem E_derivative (p : ℕ) [Fact p.Prime] :
    X^(p-1) ∣ derivative (E (ZMod p) p)-E (ZMod p) p := by
  apply X_pow_dvd_iff.mpr
  intro k h
  have t : k+1<p := by omega
  rw [coeff_sub,coeff_derivative,coefficient _ t,coefficient _ (by omega : k<p),
    Nat.factorial_succ,Nat.cast_mul,←Nat.cast_succ,sub_eq_zero,mul_inv,
    mul_right_comm,inv_mul_cancel₀ (cast_ne t (by omega)),one_mul]

theorem B_coefficient {k : ℕ} (t : k<p) : (B p).coeff k=(k:ZMod p)⁻¹ := by
  simp [B,t]

theorem B_derivative {k : ℕ} (t : k+1<p) : (derivative (B p)).coeff k=1 := by
  rw [coeff_derivative,B_coefficient t,←Nat.cast_succ,inv_mul_cancel₀ (cast_ne t (by omega))]

theorem B_relation (p : ℕ) [Fact p.Prime] :
    X^(p-1) ∣ derivative (B p)*(1-X)-1 := by
  apply X_pow_dvd_iff.mpr
  intro k h
  rw [mul_sub,mul_one,coeff_sub,coeff_sub,B_derivative (by omega)]
  cases k with
  | zero => simp
  | succ k => rw [coeff_mul_X,B_derivative (by omega),coeff_one,ite_eq_right (by omega),sub_self,sub_zero]

theorem compose_dvd {P Q : (ZMod p)[X]} {n : ℕ} (d : X^n∣P) (q : Q.coeff 0=0) :
    X^n∣P.comp Q := by
  obtain ⟨W,rfl⟩ := d
  rw [mul_comp,X_pow_comp]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_iff.mpr q) _) _

theorem deriv_log (p : ℕ) [Fact p.Prime] :
    X^(p-1) ∣ derivative (logarithm (E (ZMod p) p)) - 1 := by
  let D := E (ZMod p) p
  have q : (1-D).coeff 0=0 := by rw [coeff_sub,coefficient_zero];simp
  have t := compose_dvd (B_relation p) q
  rw [sub_comp,mul_comp,one_comp,sub_comp,one_comp,X_comp,sub_sub_cancel,mul_comm] at t
  rw [logarithm,map_neg,derivative_comp,map_sub,derivative_one,zero_sub,neg_mul,neg_neg]
  rw [show derivative D*(derivative (B p)).comp (1-D)-1 =
    (derivative D-D)*(derivative (B p)).comp (1-D)+(D*(derivative (B p)).comp (1-D)-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (E_derivative p) _) t

theorem inverse (p : ℕ) [Fact p.Prime] :
    X^p ∣ logarithm (E (ZMod p) p)-X := by
  have hp := (Fact.out : p.Prime).pos
  apply X_pow_dvd_iff.mpr
  intro k h
  cases k with
  | zero =>
    rw [coeff_sub,logarithm,coeff_neg,coeff_zero_eq_eval_zero,eval_comp,
      Polynomial.eval_sub,eval_one,←coeff_zero_eq_eval_zero,coefficient_zero,sub_self,
      ←coeff_zero_eq_eval_zero,B_coefficient hp,Nat.cast_zero,inv_zero,neg_zero]
    simp
  | succ k =>
    have r := X_pow_dvd_iff.mp (deriv_log p) k (by omega)
    rw [←derivative_X (R:=ZMod p),←map_sub,coeff_derivative,←Nat.cast_succ] at r
    exact (mul_eq_zero.mp r).resolve_right (cast_ne h (by omega))

theorem coefficient_log (Y : (ZMod p)[X]) (q : Y.coeff 0=0)
    {l : ℕ} (h : l<p) :
    (logarithm ((E (ZMod p) p).comp Y)).coeff l=Y.coeff l := by
  have r := X_pow_dvd_iff.mp (compose_dvd (inverse p) q) l h
  rw [sub_comp,X_comp,logarithm,neg_comp,comp_assoc,sub_comp,one_comp,coeff_sub,coeff_neg] at r
  rw [logarithm,coeff_neg]
  exact sub_eq_zero.mp r

#print axioms coefficient_log
end
end Proofs.Beal.VariableSplitFiltrationLog
