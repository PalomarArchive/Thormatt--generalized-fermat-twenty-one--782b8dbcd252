module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-! # Carry-free polynomial coefficient extraction

For a polynomial over the naturals, its value at one bounds every
coefficient. Pick a larger base and read coefficients as digits.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlacePack
open Polynomial
noncomputable section

def poly : List ℕ → ℕ[X]
  | [] => 0
  | a::l => C a + X * poly l

def pack (B : ℕ) (l : List ℕ) : ℕ := l.foldr (fun a b => a+B*b) 0

def digit (B x i : ℕ) := x / B^i % B

theorem eval (B : ℕ) (l : List ℕ) : (poly l).eval B = pack B l := by
  induction l with
  | nil => simp [poly,pack]
  | cons a l ih =>
    rw [poly,eval_add,eval_mul,eval_C,eval_X,ih]
    rfl

theorem coeff (l : List ℕ) (i : ℕ) : (poly l).coeff i = l[i]?.getD 0 := by
  induction l generalizing i with
  | nil => simp [poly]
  | cons a l ih =>
    cases i with
    | zero => simp [poly]
    | succ i => simp [poly,coeff_X_mul,ih]

private theorem split (p : ℕ[X]) (B : ℕ) :
    p.eval B = p.coeff 0 + B*p.divX.eval B := by
  simpa only [eval_add,eval_mul,eval_X,eval_C,add_comm] using
    congrArg (Polynomial.eval B) (X_mul_divX_add p).symm

theorem unpack {p : ℕ[X]} {B : ℕ} (bound : p.eval 1 < B) (i : ℕ) :
    p.coeff i = digit B (p.eval B) i := by
  induction i generalizing p with
  | zero =>
    have h := split p 1
    rw [one_mul] at h
    rw [digit,pow_zero,Nat.div_one,split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  | succ i ih =>
    have h := split p 1
    rw [one_mul] at h
    have e : p.eval B / B = p.divX.eval B := by
      rw [split,Nat.add_mul_div_left _ _ (by omega : 0 < B),
        Nat.div_eq_of_lt (by omega : p.coeff 0 < B),zero_add]
    rw [←coeff_divX,ih (p:=p.divX) (by omega),digit,digit,pow_succ',←Nat.div_div_eq_div_mul,e]

theorem power (l : List ℕ) (n B : ℕ) (h : pack 1 l ^ n < B) (i : ℕ) :
    (poly l ^ n).coeff i = digit B (pack B l ^ n) i := by
  rw [unpack (B:=B) (by rw [eval_pow,eval];exact h),eval_pow,eval]

#print axioms unpack
#print axioms power
end
end Proofs.Beal.VariableSplitPlacePack
