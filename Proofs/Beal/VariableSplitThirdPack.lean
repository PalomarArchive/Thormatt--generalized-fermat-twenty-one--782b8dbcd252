module

public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! # Carry-free signed packing with a periodic second coordinate

Use an integer radix for both indeterminates. Reduce the second
exponent modulo 29 by reading the resulting integer modulo B^(48·29)−1.
The bound on total coefficient mass recovers equality from congruence.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitThirdPack
set_option maxHeartbeats 1100000
set_option maxRecDepth 7500
set_option exponentiation.threshold 2000

def radix : ℕ := 2^56
def stride : ℕ := 48
def period : ℕ := stride*29
def modulus : ℤ := (radix:ℤ)^period-1

variable {M : Type*} [CommRing M]

inductive Linear (f : ℕ → M) (n : ℕ) : M → ℤ → ℕ → Prop where
  | zero : Linear f n 0 0 0
  | atom (x : ℤ) (i : ℕ) (hi : i < n) :
      Linear f n (x * f i) (x * (radix:ℤ)^i) x.natAbs
  | add {v w : M} {a b : ℤ} {s t : ℕ}
      (p : Linear f n v a s) (q : Linear f n w b t) :
      Linear f n (v+w) (a+b) (s+t)
  | inc {v : M} {a : ℤ} {s t : ℕ} (p : Linear f n v a s) (h : s ≤ t) :
      Linear f n v a t

variable {f : ℕ → M} {n : ℕ} {v : M} {a : ℤ} {s : ℕ}

theorem Linear.step (p : Linear f (n+1) v a s) :
    ∃ (x : ℤ) (v' : M) (a' : ℤ), v = x*f 0 + v' ∧ a = x + (radix:ℤ)*a' ∧
      x.natAbs ≤ s ∧ Linear (fun i => f (i+1)) n v' a' s := by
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

theorem Linear.zero_value (p : Linear f n v a s) (e : a=0) (h : s < radix) : v=0 := by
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
    have ne : (radix:ℤ) ≠ 0 := by exact_mod_cast (show radix ≠ 0 by decide)
    rw [z,zero_add,mul_eq_zero] at e
    rw [z,Int.cast_zero,zero_mul,zero_add]
    exact ih h' (e.resolve_left ne)

theorem Linear.bound (p : Linear f n v a s) : a.natAbs ≤ s*radix^(n-1) := by
  induction p with
  | zero => simp
  | atom x i hi =>
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<radix) (by omega))
  | add _ _ i j =>
    rw [Nat.add_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add i j)
  | inc _ hs i => exact i.trans (Nat.mul_le_mul_right _ hs)

theorem Linear.mod_zero (p : Linear f period v a s)
    (e : a ≡ 0 [ZMOD modulus]) (h : s+1 < radix) : v=0 := by
  apply p.zero_value _ (by omega)
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_zero_iff_dvd.mp e)
  have d : radix^(period-1) > 0 := pow_pos (by decide) _
  have u := Nat.mul_le_mul_right (radix^(period-1)) (show s+2 ≤ radix by omega)
  rw [←pow_succ',Nat.sub_add_cancel (show 1≤period by decide),Nat.add_mul] at u
  have w := p.bound
  rw [modulus,←Nat.cast_pow]
  omega

/-- Simultaneous evaluation in a commutative ring and at the integer radix.
The final parameters bound coefficient mass and degree in the first variable. -/
inductive Bound (h t : M) : M → ℤ → ℕ → ℕ → Prop where
  | atom (x : ℤ) (i j : ℕ) :
      Bound h t (x * (h^i*t^j)) (x * (radix:ℤ)^(i+stride*j)) x.natAbs i
  | add {v w : M} {a b : ℤ} {s u k l : ℕ}
      (p : Bound h t v a s k) (q : Bound h t w b u l) :
      Bound h t (v+w) (a+b) (s+u) (max k l)
  | inc {v : M} {a : ℤ} {s u k l : ℕ} (p : Bound h t v a s k) (hs : s ≤ u) (hk : k ≤ l) :
      Bound h t v a u l
  | congr {v : M} {a b : ℤ} {s k : ℕ} (p : Bound h t v a s k)
      (eq : a ≡ b [ZMOD modulus]) : Bound h t v b s k

variable {h t w : M} {b : ℤ} {u k l : ℕ}

theorem Bound.mul (p : Bound h t v a s k) (q : Bound h t w b u l) :
    Bound h t (v*w) (a*b) (s*u) (k+l) := by
  induction p generalizing w b u l with
  | atom x i j =>
    induction q with
    | atom y i' j' =>
      have e := Bound.atom (h:=h) (t:=t) (x*y) (i+i') (j+j')
      rw [Int.cast_mul,Int.natAbs_mul,
        show i+i'+stride*(j+j') = i+stride*j+(i'+stride*j') by ring,
        pow_add,pow_add,pow_add] at e
      convert e using 1 <;> ring
    | add _ _ e g =>
      rw [mul_add,mul_add,Nat.mul_add]
      exact (e.add g).inc le_rfl (by omega)
    | inc _ hs hk e =>
      exact e.inc (Nat.mul_le_mul_left _ hs) (Nat.add_le_add_left hk _)
    | congr _ eq e => exact e.congr (eq.mul_left _)
  | add _ _ e g =>
    rw [add_mul,add_mul,Nat.add_mul]
    exact ((e q).add (g q)).inc le_rfl (by omega)
  | inc _ hs hk e =>
    exact (e q).inc (Nat.mul_le_mul_right _ hs) (Nat.add_le_add_right hk _)
  | congr _ eq e => exact (e q).congr (eq.mul_right _)

theorem Bound.neg (p : Bound h t v a s k) : Bound h t (-v) (-a) s k := by
  induction p with
  | atom x i j =>
    have e := Bound.atom (h:=h) (t:=t) (-x) i j
    rwa [Int.cast_neg,Int.natAbs_neg,neg_mul,neg_mul] at e
  | add _ _ e g =>
    rw [neg_add,neg_add]
    exact e.add g
  | inc _ hs hk e => exact e.inc hs hk
  | congr _ eq e => exact e.congr eq.neg

noncomputable def decode (h t : M) (i : ℕ) : M := h^(i%stride)*t^(i/stride)

theorem Bound.flat (p : Bound h t v a s k) (hk : k < stride) (ht : t^29=1) :
    ∃ c : ℤ, a ≡ c [ZMOD modulus] ∧ Linear (decode h t) period v c s := by
  induction p with
  | atom x i j =>
    have lt : i+stride*(j%29)<period := by unfold period stride at *;omega
    have e := Linear.atom (f:=decode h t) x (i+stride*(j%29)) lt
    simp only [decode,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (show 0<stride by decide),
      Nat.mod_eq_of_lt hk,Nat.div_eq_of_lt hk,zero_add] at e
    rw [pow_eq_pow_mod j ht]
    refine ⟨_,?_,e⟩
    apply Int.ModEq.mul_left
    have pow : (radix:ℤ)^period ≡ 1 [ZMOD modulus] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-1,by unfold modulus;ring⟩
    rw [show i+stride*j=i+stride*(j%29)+period*(j/29) by
      unfold period stride;omega,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using
      (pow.pow (j/29)).mul_left ((radix:ℤ)^(i+stride*(j%29)))
  | add _ _ e g =>
    obtain ⟨x,hx,i⟩ := e (by omega)
    obtain ⟨y,hy,j⟩ := g (by omega)
    exact ⟨_,hx.add hy,i.add j⟩
  | inc _ hs hd e =>
    obtain ⟨x,hx,i⟩ := e (hd.trans_lt hk)
    exact ⟨x,hx,i.inc hs⟩
  | congr _ eq e =>
    obtain ⟨x,hx,i⟩ := e hk
    exact ⟨x,eq.symm.trans hx,i⟩

theorem Bound.zero_value (p : Bound h t v a s k) (eq : a % modulus = 0)
    (hs : s+1 < radix) (hk : k < stride) (ht : t^29=1) : v = 0 := by
  obtain ⟨_,e,q⟩ := p.flat hk ht
  exact q.mod_zero (e.symm.trans (Int.modEq_zero_iff_dvd.mpr (Int.dvd_of_emod_eq_zero eq))) hs

#print axioms Bound.zero_value
#print axioms Bound.mul
end Proofs.Beal.VariableSplitThirdPack
