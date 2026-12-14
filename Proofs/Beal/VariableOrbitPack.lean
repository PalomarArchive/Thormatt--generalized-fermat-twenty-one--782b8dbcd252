module

public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! # Signed radix certificates for products at roots of unity

Fold the exponent modulo an arbitrary positive period. The integer evaluation
is performed modulo B^n−1, including after intermediate products. A strict
bound on coefficient mass recovers exact equality over any commutative ring
in which the second evaluation point has n-th power one.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPack
set_option maxHeartbeats 650000

def modulus (B n : ℕ) : ℤ := (B:ℤ)^n-1

variable {M : Type*} [CommRing M]

inductive Linear (B : ℕ) (f : ℕ → M) (n : ℕ) : M → ℤ → ℕ → Prop where
  | zero : Linear B f n 0 0 0
  | atom (x : ℤ) (i : ℕ) (hi : i < n) :
      Linear B f n (x * f i) (x * (B:ℤ)^i) x.natAbs
  | add {v w : M} {a b : ℤ} {s t : ℕ}
      (p : Linear B f n v a s) (q : Linear B f n w b t) :
      Linear B f n (v+w) (a+b) (s+t)
  | inc {v : M} {a : ℤ} {s t : ℕ} (p : Linear B f n v a s) (h : s ≤ t) :
      Linear B f n v a t

variable {B : ℕ} {f : ℕ → M} {n : ℕ} {v : M} {a : ℤ} {s : ℕ}

theorem Linear.step (p : Linear B f (n+1) v a s) :
    ∃ (x : ℤ) (v' : M) (a' : ℤ), v = x*f 0 + v' ∧ a = x + (B:ℤ)*a' ∧
      x.natAbs ≤ s ∧ Linear B (fun i => f (i+1)) n v' a' s := by
  induction p with
  | zero => exact ⟨0,0,0,by simp,by simp,le_rfl,.zero⟩
  | atom x i hi =>
    cases i with
    | zero => exact ⟨x,0,0,by simp,by simp,le_rfl,Linear.zero.inc (Nat.zero_le _)⟩
    | succ i =>
      refine ⟨0, _, _, by simp, ?_, Nat.zero_le _, Linear.atom x i (Nat.lt_of_succ_lt_succ hi)⟩
      rw [pow_succ]
      ring
  | add _ _ i j =>
    obtain ⟨x,v,a,rfl,rfl,hx,h⟩ := i
    obtain ⟨y,w,b,rfl,rfl,hy,k⟩ := j
    exact ⟨x+y,v+w,a+b,by rw [Int.cast_add]; ring,by ring,
      (Int.natAbs_add_le _ _).trans (Nat.add_le_add hx hy),h.add k⟩
  | inc _ hs i =>
    obtain ⟨x,v,a,rfl,rfl,hx,h⟩ := i
    exact ⟨x,v,a,rfl,rfl,hx.trans hs,h.inc hs⟩

theorem Linear.zero_value (p : Linear B f n v a s) (e : a=0) (h : s < B) : v=0 := by
  induction n generalizing f v a with
  | zero =>
    clear e h
    induction p with
    | zero => rfl
    | atom _ i hi => omega
    | add _ _ i j => rw [i,j,add_zero]
    | inc _ _ i => exact i
  | succ n ih =>
    obtain ⟨x,v',a',rfl,rfl,hx,h'⟩ := p.step
    have z : x=0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      · exact ⟨-a',by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left e⟩
      simpa using hx.trans_lt h
    have ne : (B:ℤ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
    rw [z,zero_add,mul_eq_zero] at e
    rw [z,Int.cast_zero,zero_mul,zero_add]
    exact ih h' (e.resolve_left ne)

theorem Linear.bound (pos : 0<B) (p : Linear B f n v a s) : a.natAbs ≤ s*B^(n-1) := by
  induction p with
  | zero => simp
  | atom x i hi =>
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by omega))
  | add _ _ i j =>
    rw [Nat.add_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add i j)
  | inc _ hs i => exact i.trans (Nat.mul_le_mul_right _ hs)

theorem Linear.mod_zero (hn : 0<n) (p : Linear B f n v a s)
    (e : a ≡ 0 [ZMOD modulus B n]) (h : s+1 < B) : v=0 := by
  apply p.zero_value _ (by omega)
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_zero_iff_dvd.mp e)
  have d : B^(n-1) > 0 := pow_pos (by omega) _
  have u := Nat.mul_le_mul_right (B^(n-1)) (show s+2 ≤ B by omega)
  rw [←pow_succ',Nat.sub_add_cancel hn,Nat.add_mul] at u
  have w := p.bound (by omega)
  rw [modulus,←Nat.cast_pow]
  omega

inductive Bound (B n : ℕ) (z : M) : M → ℤ → ℕ → Prop where
  | atom (x : ℤ) (i : ℕ) : Bound B n z (x*z^i) (x*(B:ℤ)^i) x.natAbs
  | add {v w : M} {a b : ℤ} {s u : ℕ}
      (p : Bound B n z v a s) (q : Bound B n z w b u) :
      Bound B n z (v+w) (a+b) (s+u)
  | congr {v : M} {a b : ℤ} {s : ℕ} (p : Bound B n z v a s)
      (eq : a ≡ b [ZMOD modulus B n]) : Bound B n z v b s

variable {z w : M} {b : ℤ} {u : ℕ}

theorem Bound.const (x : ℤ) : Bound B n z (x:M) x x.natAbs := by
  simpa using Bound.atom (B:=B) (n:=n) (z:=z) x 0

theorem Bound.zero : Bound B n z 0 0 0 := by
  simpa using Bound.const (B:=B) (n:=n) (z:=z) 0

theorem Bound.one : Bound B n z 1 1 1 := by
  simpa using Bound.const (B:=B) (n:=n) (z:=z) 1

theorem Bound.reduce (p : Bound B n z v a s) : Bound B n z v (a%modulus B n) s :=
  p.congr (by simp [Int.ModEq])

theorem Bound.mul (p : Bound B n z v a s) (q : Bound B n z w b u) :
    Bound B n z (v*w) (a*b) (s*u) := by
  induction p generalizing w b u with
  | atom x i =>
    induction q with
    | atom y j =>
      have e := Bound.atom (B:=B) (n:=n) (z:=z) (x*y) (i+j)
      rw [Int.cast_mul,Int.natAbs_mul,pow_add,pow_add] at e
      convert e using 1 <;> ring
    | add _ _ e g =>
      rw [mul_add,mul_add,Nat.mul_add]
      exact e.add g
    | congr _ eq e => exact e.congr (eq.mul_left _)
  | add _ _ e g =>
    rw [add_mul,add_mul,Nat.add_mul]
    exact (e q).add (g q)
  | congr _ eq e => exact (e q).congr (eq.mul_right _)

theorem Bound.flat (p : Bound B n z v a s) (hn : 0<n) (hz : z^n=1) :
    ∃ c : ℤ, a ≡ c [ZMOD modulus B n] ∧ Linear B (fun j => z^j) n v c s := by
  induction p with
  | atom x i =>
    rw [pow_eq_pow_mod i hz]
    refine ⟨_,?_,Linear.atom x (i%n) (Nat.mod_lt _ hn)⟩
    apply Int.ModEq.mul_left
    have pow : (B:ℤ)^n ≡ 1 [ZMOD modulus B n] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-1,by unfold modulus;ring⟩
    conv_lhs => rw [← Nat.mod_add_div i n,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using
      (pow.pow (i/n)).mul_left ((B:ℤ)^(i%n))
  | add _ _ e g =>
    obtain ⟨x,hx,i⟩ := e
    obtain ⟨y,hy,j⟩ := g
    exact ⟨_,hx.add hy,i.add j⟩
  | congr _ eq e =>
    obtain ⟨x,hx,i⟩ := e
    exact ⟨x,eq.symm.trans hx,i⟩

theorem Bound.zero_value (p : Bound B n z v a s) (eq : a % modulus B n = 0)
    (hs : s+1 < B) (hn : 0<n) (hz : z^n=1) : v = 0 := by
  obtain ⟨_,e,q⟩ := p.flat hn hz
  exact q.mod_zero hn (e.symm.trans (Int.modEq_zero_iff_dvd.mpr (Int.dvd_of_emod_eq_zero eq))) hs

#print axioms Bound.zero_value
#print axioms Bound.mul
end Proofs.Beal.VariableOrbitPack
