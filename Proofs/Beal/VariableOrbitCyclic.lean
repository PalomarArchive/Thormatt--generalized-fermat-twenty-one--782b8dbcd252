module

public import Proofs.Beal.VariableOrbitProducts
import Mathlib.Tactic

/-! # Iterated products in a cyclic polynomial ring of positive characteristic

Signed radix packing recovers each coefficient when twice the coefficient
mass is smaller than the base. After a product, reduce all coefficients
modulo q and repack. This keeps the required radix independent of the
number of factors. The cyclic exponent period n and q may coincide.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCyclic
open VariableOrbitPack VariableOrbitProducts
set_option maxHeartbeats 800000
set_option maxRecDepth 9000

def low (m a : ℤ) : ℤ := (a+m/2)%m-m/2
def rest (m a : ℤ) : ℤ := (a+m/2)/m

private theorem low_eq {m a : ℤ} (h : 2*a.natAbs+2 < m) : low m a = a := by
  unfold low
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private theorem low_mod {m a b : ℤ} (h : 2*a.natAbs+2 < m)
    (e : a ≡ b [ZMOD m]) : low m b = a := by
  unfold low
  rw [←show (a+m/2)%m = (b+m/2)%m from e.add_right _]
  exact low_eq h

private theorem rest_eq {m a b : ℤ} (h : 2*a.natAbs+2 < m) :
    rest m (a+m*b) = b := by
  unfold rest
  rw [add_right_comm,Int.add_mul_ediv_left _ _ (by omega : m ≠ 0),
    Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]

def trim (B q : ℕ) : ℕ → ℤ → ℤ
  | 0,_ => 0
  | n+1,a => low B a % q + B*trim B q n (rest B a)

def compress (B n q : ℕ) (a : ℤ) := trim B q n (low (modulus B n) a)

variable {R : Type*} [CommRing R] {n q B : ℕ} {x v : R} {a : ℤ} {s : ℕ}

private theorem int_mod (hq : (q:R)=0) (a : ℤ) : ((a%q:ℤ):R) = (a:R) := by
  have e := congrArg (Int.castRingHom R) (Int.emod_add_mul_ediv a q)
  simpa only [map_add,map_mul,Int.coe_castRingHom,Int.cast_natCast,hq,zero_mul,add_zero] using e

private theorem project (hq : (q:R)=0) (pq : 0<q) {m k : ℕ}
    (p : Linear B (fun i => x^(i+k)) m v a s) (hs : 2*s+2<B) :
    ∃ w ≤ m*q, Bound B n x v (trim B q m a*(B:ℤ)^k) w := by
  induction m generalizing a k v with
  | zero =>
    have e : a=0 := by
      have z : ∀ (l : ℕ) (f : ℕ → R) (r : R) (b : ℤ) (y : ℕ),
          Linear B f l r b y → l=0 → b=0 := by
        intro l f r b y h
        induction h with
        | zero => simp
        | atom x i hi => omega
        | add _ _ ih jh => intro h; rw [ih h,jh h,zero_add]
        | inc _ _ ih => exact ih
      exact z _ _ _ _ _ p rfl
    rw [p.zero_value e (by omega),trim,zero_mul,zero_mul]
    exact ⟨0,Nat.zero_le _,Bound.zero⟩
  | succ m ih =>
    obtain ⟨d,v',a',rfl,rfl,hd,p'⟩ := p.step
    simp only [add_right_comm _ 1 k,add_assoc] at p'
    obtain ⟨w,hw,h⟩ := ih (k:=k+1) p'
    have lo : low B (d+B*a')=d := low_mod (by omega) (by simp [Int.ModEq])
    have lt := Int.emod_lt_of_pos d (by exact_mod_cast pq : (0:ℤ)<q)
    have nn := Int.emod_nonneg d (by omega : (q:ℤ)≠0)
    refine ⟨(d%q:ℤ).natAbs+w,by rw [Nat.succ_mul]; omega,?_⟩
    rw [trim,lo,rest_eq (by omega),zero_add,add_mul,
      show (B:ℤ)*trim B q m a'*(B:ℤ)^k=trim B q m a'*(B:ℤ)^(k+1) by ring]
    have t := Bound.atom (z:=x) (B:=B) (n:=n) (d%q) k
    rw [int_mod hq] at t
    exact t.add h

theorem small (hq : (q:R)=0) (pq : 0<q) (hn : 0<n) (hx : x^n=1)
    (p : Bound B n x v a s) (hs : 2*s+4<B) :
    ∃ w ≤ n*q, Bound B n x v (compress B n q a) w := by
  obtain ⟨b,hb,k⟩ := p.flat hn hx
  have lt : 2*b.natAbs+2 < modulus B n := by
    have pos : 0 < B^(n-1) := pow_pos (by omega) _
    have u := Nat.mul_le_mul_right (B^(n-1)) (show 2*s+5 ≤ B by omega)
    rw [←pow_succ',Nat.sub_add_cancel hn,Nat.add_mul,mul_assoc] at u
    have t := k.bound (by omega)
    rw [modulus,←Nat.cast_pow]
    omega
  rw [compress,low_mod lt hb.symm]
  simpa only [pow_zero,mul_one,Nat.add_zero] using
    (project (n:=n) (k:=0) hq pq k (show 2*s+2<B by omega))

def powCode (m a : ℤ) : ℕ → ℤ
  | 0 => 1
  | i+1 => powCode m a i * a % m

theorem powBound (p : Bound B n x v a s) (d : ℕ) :
    Bound B n x (v^d) (powCode (modulus B n) a d) (s^d) := by
  induction d with
  | zero => simp only [pow_zero,powCode]; exact Bound.one
  | succ d h =>
    rw [pow_succ,pow_succ,powCode]
    exact (h.mul p).reduce

abbrev Block := Row × ℕ

def run (B n q : ℕ) : List Block → ℤ
  | [] => 1
  | (r,d)::l => compress B n q (powCode (modulus B n) (value (B:ℤ) r) d * run B n q l)

def safe (B n q : ℕ) (b : Block) : Bool :=
  decide (2*(mass b.1 ^ b.2 * (n*q)) + 4 < B)

def eval (x : R) (b : Block) := value x b.1 ^ b.2

theorem run_sound (hq : (q:R)=0) (pq : 0<q) (hn : 0<n) (hx : x^n=1)
    (l : List Block) (hs : l.all (safe B n q)) :
    ∃ w ≤ n*q, Bound B n x (l.map (eval x)).prod (run B n q l) w := by
  induction l with
  | nil => exact ⟨1,Nat.mul_pos hn pq,Bound.one⟩
  | cons b l h =>
    obtain ⟨r,d⟩ := b
    rw [List.all_cons,Bool.and_eq_true,safe,decide_eq_true_eq] at hs
    obtain ⟨w,hw,k⟩ := h hs.2
    exact small hq pq hn hx ((powBound (row B n x r) d).mul k)
      ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hw)) 4).trans_lt hs.1)

def Check (B n q : ℕ) (l : List Block) (target : ℤ) : Prop :=
  l.all (safe B n q) ∧ run B n q l = target ∧ n*q+target.natAbs+1 < B

instance (l : List Block) (target : ℤ) : Decidable (Check B n q l target) := by
  unfold Check
  infer_instance

theorem sound (hq : (q:R)=0) (pq : 0<q) (hn : 0<n) (hx : x^n=1)
    {l : List Block} {t : ℤ} (c : Check B n q l t) :
    (l.map (eval x)).prod = (t:R) := by
  obtain ⟨w,hw,k⟩ := run_sound hq pq hn hx l c.1
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg,←Int.cast_neg]
  apply (k.add (Bound.const (-t))).zero_value _ _ hn hx
  · rw [c.2.1,add_neg_cancel,Int.zero_emod]
  · rw [Int.natAbs_neg]
    exact (Nat.add_le_add_right (Nat.add_le_add_right hw _) _).trans_lt c.2.2

variable {r s' : ℕ}

def table (f : Fin r → Fin s' → Block) : List Block :=
  (List.finRange r).flatMap fun i => (List.finRange s').map (f i)

theorem rectangle (hq : (q:R)=0) (pq : 0<q) (hn : 0<n) (hx : x^n=1)
    (f : Fin r → Fin s' → Block) {t : ℤ} (c : Check B n q (table f) t) :
    (∏ i, ∏ j, eval x (f i j)) = (t:R) := by
  have flat (l : List (Fin r)) :
      ((l.flatMap fun i => (List.finRange s').map (f i)).map (eval x)).prod =
        (l.map fun i => ∏ j, eval x (f i j)).prod := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,List.map_append,List.prod_append,ih,List.map_cons,List.prod_cons]
      congr 1
      rw [List.map_map,←List.prod_toFinset _ (List.nodup_finRange _)]
      simp
  rw [←sound hq pq hn hx c,table,flat,←List.prod_toFinset _ (List.nodup_finRange _)]
  simp

#print axioms sound
#print axioms rectangle
end Proofs.Beal.VariableOrbitCyclic
