module

public import Proofs.Beal.VariableResidue
import Mathlib.Tactic

/-! # Exact cyclic convolution by Kronecker substitution

For nonnegative coefficients the sum of the convolution is the product
of the sums. Pick a base two larger than this bound. The encoded cyclic
product is then strictly less than B^p−1, so reduction modulo B^p−1
returns its exact digits. Reconstructing the list length separately
preserves trailing zeroes.
-/

@[expose] public section
namespace Proofs.Beal.VariableResiduePacked
open VariableResidue
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def encode (B : ℕ) : Poly → ℕ
  | [] => 0
  | x::a => x + B * encode B a

def decode (B : ℕ) : ℕ → ℕ → Poly
  | 0, _ => []
  | n+1, v => v % B :: decode B n (v/B)

private theorem decode_encode (B : ℕ) (a : Poly) (ha : a.sum+2 ≤ B) :
    decode B a.length (encode B a) = a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.sum_cons] at ha
    have lt : x < B := by omega
    rw [List.length_cons,encode,decode,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,
      Nat.add_mul_div_left _ _ (by omega : 0 < B), Nat.div_eq_of_lt lt,zero_add,ih (by omega)]

private theorem bound (B n : ℕ) (a : Poly) (ha : a.sum+2 ≤ B) (hn : a.length ≤ n) :
    encode B a + 1 ≤ B^n ∧ (0<n → encode B a+2 ≤ B^n) := by
  induction n generalizing a with
  | zero =>
    have e : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [e,encode]
  | succ n ih =>
    cases a with
    | nil =>
      have h : B ≤ B^(n+1) := Nat.le_self_pow (by omega) B
      simp only [List.sum_nil] at ha
      simp only [encode]
      omega
    | cons x a =>
      rw [List.sum_cons] at ha
      rw [List.length_cons] at hn
      have h := Nat.mul_le_mul_left B (ih a (by omega) (by omega)).1
      rw [Nat.mul_add,mul_one] at h
      rw [encode,pow_succ']
      omega

private theorem sum_plus (a b : Poly) : (plus a b).sum = a.sum + b.sum := by
  induction a generalizing b with
  | nil => simp [plus]
  | cons x a ih =>
    cases b with
    | nil => simp [plus]
    | cons y b =>
      simp only [plus,List.sum_cons,ih]
      omega

private theorem length_plus (a b : Poly) : (plus a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [plus]
  | cons x a ih =>
    cases b with
    | nil => simp [plus]
    | cons y b =>
      simp only [plus,List.length_cons,ih]
      omega

private theorem sum_timesNat (x : ℕ) (b : Poly) : (timesNat x b).sum = x*b.sum := by
  unfold timesNat
  induction b with
  | nil => simp
  | cons y b ih => rw [List.map_cons,List.sum_cons,ih,List.sum_cons,mul_add]

private theorem sum_rotate (p : ℕ) (a : Poly) : (rotate p a).sum = a.sum := by
  rw [rotate,sum_plus,List.sum_cons,zero_add,←List.sum_append,List.take_append_drop]

private theorem sum_times (p : ℕ) (a b : Poly) : (times p a b).sum = a.sum*b.sum := by
  induction a with
  | nil => simp [times]
  | cons x a ih =>
    rw [times,sum_plus,sum_timesNat,sum_rotate,ih,List.sum_cons,add_mul]

def size (p t : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let l := size p t n
    max t (max (min (p-1) l+1) (l-(p-1)))

private theorem length_times (p : ℕ) (a b : Poly) :
    (times p a b).length = size p b.length a.length := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [times,length_plus,timesNat,List.length_map,rotate,List.length_cons,
      List.length_take,List.length_drop,ih,size]

private theorem size_le (p t n : ℕ) (hp : 0 < p) (ht : t ≤ p) : size p t n ≤ p := by
  induction n with
  | zero => simp [size]
  | succ n ih => rw [size]; omega

private theorem eval_encode (m B : ℕ) (a : Poly) :
    (encode B a : ZMod m) = ev (B:ZMod m) a := by
  induction a with
  | nil => simp [encode,ev]
  | cons x a ih => rw [encode,ev,Nat.cast_add,Nat.cast_mul,ih]

private theorem encode_times (p B : ℕ) (hp : 0 < p) (a b : Poly)
    (hb : b.length ≤ p) (hB : a.sum*b.sum+2 ≤ B) :
    encode B (times p a b) = (encode B a * encode B b) % (B^p-1) := by
  have len : (times p a b).length ≤ p := by
    rw [length_times]
    exact size_le _ _ _ hp hb
  have h := (bound B p (times p a b) (by rwa [sum_times]) len).2 hp
  have hz : (B:ZMod (B^p-1))^p = 1 := by
    rw [←Nat.cast_pow]
    have eq : B^p = B^p-1+1 := by omega
    exact (congrArg (fun n : ℕ => (n:ZMod (B^p-1))) eq).trans (by simp)
  have eq : (encode B (times p a b):ZMod (B^p-1)) =
      ((encode B a * encode B b : ℕ):ZMod (B^p-1)) := by
    rw [Nat.cast_mul,eval_encode,eval_encode,eval_encode,ev_times a b hp hz]
  have md := (ZMod.natCast_eq_natCast_iff ..).mp eq
  exact (Nat.mod_eq_of_lt (by omega : encode B (times p a b) < B^p-1)).symm.trans md

def convolution (p : ℕ) (a b : Poly) : Poly :=
  if 0<p ∧ b.length ≤ p then
    let B := a.sum*b.sum+2
    decode B (size p b.length a.length) ((encode B a * encode B b) % (B^p-1))
  else times p a b

theorem times_eq (p : ℕ) (a b : Poly) : times p a b = convolution p a b := by
  unfold convolution
  split
  · next h =>
      dsimp only
      rw [←encode_times _ _ h.1 _ _ h.2 le_rfl,←length_times,
        decode_encode _ _ (by rw [sum_times])]
  · rfl

def powers (p : ℕ) (a : Poly) : ℕ → Poly
  | 0 => [1]
  | n+1 => convolution p a (powers p a n)

theorem power_eq (p : ℕ) (a : Poly) (n : ℕ) : power p a n = powers p a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power,powers,ih,times_eq]

#print axioms times_eq
#print axioms power_eq

end Proofs.Beal.VariableResiduePacked
