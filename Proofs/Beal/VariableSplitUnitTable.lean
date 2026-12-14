module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Check sparse formal sums in one packed integer

Encode a nonnegative term (i,c) as c·B^i. A bound on the total mass
rules out carries. Equality of two packed expressions then implies
equality under every evaluation of the indices in the prime field.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitTable
set_option maxHeartbeats 900000
set_option maxRecDepth 9000

def B : ℕ := 65536

/-- A nonnegative combination of powers, evaluated against f and in radix B. -/
private inductive Raw (f : ℕ → (ZMod 29)) (n : ℕ) : (ZMod 29) → ℕ → ℕ → Prop
  | zero : Raw f n 0 0 0
  | atom (c i : ℕ) (h : i < n) : Raw f n (c*f i) (c*B^i) c
  | add {v w : (ZMod 29)} {a b s t : ℕ} (p : Raw f n v a s) (q : Raw f n w b t) :
      Raw f n (v+w) (a+b) (s+t)

variable {f : ℕ → (ZMod 29)} {n a b s t : ℕ} {v w : (ZMod 29)}

private theorem Raw.bound (p : Raw f n v a s) : a ≤ s*B^(n-1) := by
  induction p with
  | zero => simp
  | atom c i h =>
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<B) (by omega))
  | add _ _ h k => rw [Nat.add_mul]; exact Nat.add_le_add h k

private theorem Raw.step (p : Raw f (n+1) v a s) :
    ∃ (c x u : ℕ) (y : (ZMod 29)), v=c*f 0+y ∧ a=c+B*x ∧ s=c+u ∧
      Raw (fun i => f (i+1)) n y x u := by
  induction p with
  | zero => exact ⟨0,0,0,0,by simp,by simp,by simp,.zero⟩
  | atom c i h =>
    cases i with
    | zero => exact ⟨c,0,0,0,by simp,by simp,by simp,.zero⟩
    | succ i =>
      refine ⟨0,_,_,_,by simp,?_,by simp,Raw.atom c i (by omega)⟩
      rw [pow_succ]; ring
  | add _ _ p q =>
    obtain ⟨c,x,u,y,rfl,rfl,rfl,h⟩ := p
    obtain ⟨d,z,t,w,rfl,rfl,rfl,k⟩ := q
    exact ⟨c+d,_,_,_,by push_cast; ring,by ring,by ring,h.add k⟩

private theorem Raw.same (p : Raw f n v a s) (q : Raw f n w b t) (e : a=b)
    (h : s<B) (k : t<B) : v=w := by
  induction n generalizing f a b s t v w with
  | zero =>
    have trivial {V : (ZMod 29)} {x y : ℕ} (u : Raw f 0 V x y) : V = 0 := by
      induction u with
      | zero => rfl
      | atom _ _ hi => omega
      | add _ _ i j => rw [i,j,add_zero]
    exact (trivial p).trans (trivial q).symm
  | succ n ih =>
    obtain ⟨c,x,u,y,rfl,rfl,rfl,p'⟩ := p.step
    obtain ⟨d,z,r,b,rfl,rfl,rfl,q'⟩ := q.step
    have cd : c=d := by
      have hd := congrArg (· % B) e
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : c<B),Nat.mod_eq_of_lt (by omega : d<B)] at hd
      exact hd
    subst d
    have eq := Nat.eq_of_mul_eq_mul_left (by decide : 0<B) (Nat.add_left_cancel e)
    rw [ih p' q' eq (by omega) (by omega)]



abbrev Entry := ℕ × ℕ

def code (l : List Entry) := (l.map fun x => x.2 * B^x.1).sum
def mass (l : List Entry) := (l.map Prod.snd).sum
def eval (f : ℕ → ZMod 29) (l : List Entry) :=
  (l.map fun x => (x.2 : ZMod 29) * f x.1).sum

private theorem enc (f : ℕ → ZMod 29) (l : List Entry) (n : ℕ)
    (h : ∀ x ∈ l, x.1<n) : Raw f n (eval f l) (code l) (mass l) := by
  induction l with
  | nil => exact .zero
  | cons x xs ih =>
    simp only [eval,code,mass,List.map_cons,List.sum_cons]
    exact (Raw.atom _ _ (h x List.mem_cons_self)).add
      (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

def times29 (l : List Entry) : List Entry := l.map (fun x => (x.1,29*x.2))

theorem checked (n : ℕ) (l q : List Entry) (range : ∀ x ∈ l, x.1<n)
    (digits : ∀ x ∈ times29 q, x.1<n)
    (h : code l = code (times29 q)) (left : mass l < B) (right : mass (times29 q) < B)
    (f : ℕ → ZMod 29) : eval f l = 0 := by
  rw [(enc f l n range).same (enc f (times29 q) n digits) h left right]
  clear digits h right
  induction q with
  | nil => rfl
  | cons x xs ih =>
    simp only [eval,times29,List.map_cons,List.sum_cons,Nat.cast_mul,ZMod.natCast_self,
      zero_mul,zero_add] at *
    exact ih

theorem append (f : ℕ → ZMod 29) (l q : List Entry) :
    eval f (l++q) = eval f l + eval f q := by simp [eval]

#print axioms checked
end Proofs.Beal.VariableSplitUnitTable
