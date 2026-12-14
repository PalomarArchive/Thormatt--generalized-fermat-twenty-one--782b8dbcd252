module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Natural-number arithmetic for the prime 197

Work modulo 197 in the quadratic ring with ω² = ω − 1. The
executable operations use pairs of naturals. Binary powers reduce
after every multiplication. The norm of the difference from one
provides a finite unit test.
-/

@[expose] public section
namespace Proofs.Beal.VariableR1379Pair

set_option maxHeartbeats 900000
set_option maxRecDepth 8500
set_option exponentiation.threshold 1024

def M : ℕ := 197^1
instance : NeZero M := ⟨by decide⟩
abbrev R := ZMod M
abbrev A := QuadraticAlgebra R (-1) 1
abbrev Pair := ℕ × ℕ

def ev (x : Pair) : A := ⟨x.1,x.2⟩

def add (x y : Pair) : Pair :=
  ((x.1+y.1)%M, (x.2+y.2)%M)

def mul (x y : Pair) : Pair :=
  let z := x.2*y.2
  ((x.1*y.1+M-z%M)%M, (x.1*y.2+x.2*y.1+z)%M)

def scale (n : ℕ) (x : Pair) : Pair := ((n*x.1)%M,(n*x.2)%M)

def binary (x : Pair) : ℕ → ℕ → Pair
  | 0, _ => (1,0)
  | k+1, n =>
    let y := binary x k (n/2)
    let z := mul y y
    if n%2 = 0 then z else mul z x

def pow (x : Pair) (n : ℕ) : Pair := binary x (n.log2+1) n

theorem ev_zero : ev (0,0) = 0 := by simp [ev]
theorem ev_one : ev (1,0) = 1 := by simp [ev]

theorem ev_add (x y : Pair) : ev (add x y) = ev x + ev y := by
  apply QuadraticAlgebra.ext <;> simp [ev,add,ZMod.natCast_mod]

theorem ev_mul (x y : Pair) : ev (mul x y) = ev x * ev y := by
  have h : x.2*y.2%M ≤ x.1*y.1+M :=
    le_trans (Nat.mod_lt _ (NeZero.pos M)).le (Nat.le_add_left _ _)
  apply QuadraticAlgebra.ext <;> simp [ev,mul,ZMod.natCast_mod,Nat.cast_sub h]
  ring

theorem ev_scale (n : ℕ) (x : Pair) : ev (scale n x) = (n : A) * ev x := by
  apply QuadraticAlgebra.ext <;> simp [ev,scale,ZMod.natCast_mod]

private theorem ev_binary (x : Pair) (k n : ℕ) (h : n < 2^k) :
    ev (binary x k n) = ev x ^ n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    rw [binary,ev_one,show n=0 by omega,pow_zero]
  | succ k ih =>
    rw [pow_succ] at h
    have small : n/2 < 2^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    rw [binary]
    split
    · rw [ev_mul,ih _ small,←pow_add,show n/2+n/2 = n by omega]
    · rw [ev_mul,ev_mul,ih _ small,←pow_add,←pow_succ,show n/2+n/2+1 = n by omega]

theorem ev_pow (x : Pair) (n : ℕ) : ev (pow x n) = ev x ^ n := by
  apply ev_binary
  by_cases hn : n = 0
  · exact hn ▸ (by decide : 0 < 2 ^ (Nat.log2 0 + 1))
  exact (Nat.log2_lt hn).mp (Nat.lt_succ_self _)

def norm (x : Pair) : ℕ :=
  let y := x.1+M-1
  y*y + y*x.2 + x.2*x.2

def good (x : Pair) : Prop := ¬ 197 ∣ norm x

instance (x : Pair) : Decidable (good x) := by unfold good; infer_instance

private theorem norm_eq (x : Pair) : QuadraticAlgebra.norm (ev x - 1) = (norm x : R) := by
  have h : 1 ≤ x.1 + M := le_trans (NeZero.pos M) (Nat.le_add_left _ _)
  simp only [QuadraticAlgebra.norm_def,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,ev,norm,Nat.cast_add,Nat.cast_mul,
    Nat.cast_sub h,Nat.cast_one,ZMod.natCast_self]
  ring

theorem unit (x : Pair) (h : good x) : IsUnit (ev x - 1) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit,norm_eq]
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 197)
    (by decide : 0 < 1)).mpr h

#print axioms ev_zero
#print axioms ev_one
#print axioms ev_add
#print axioms ev_mul
#print axioms ev_scale
#print axioms ev_pow
#print axioms unit

end Proofs.Beal.VariableR1379Pair
