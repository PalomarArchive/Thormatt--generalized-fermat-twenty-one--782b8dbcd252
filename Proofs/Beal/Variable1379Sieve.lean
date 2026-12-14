module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Three circular unit coordinates at the auxiliary prime 27581

Six embeddings give identical symbols for every word. Their nonzero
normalized values must agree. Testing these equalities at all possible
values of ab/(a+b)² forces the slope, including the case where one
of the numerators is zero. Two additional embeddings then distinguish
the nonconstant coordinates.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Sieve

set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4000
scoped instance : Fact (Nat.Prime 27581) := ⟨by norm_num⟩

abbrev L := ZMod 27581
abbrev V := ZMod 7
abbrev I := Fin 8

inductive Disk where
  | axis | positive | negative
deriving DecidableEq

def H {R : Type*} [CommRing R] (b : Disk) (d : R) : R :=
  match b with
  | .axis => 1
  | .positive => 4-d
  | .negative => d

def D : I → L := ![18439,26444,2400,4439,26712,20227,12860,4895]
def C₁ : I → V := ![2,2,2,2,2,2,0,4]
def C₂ : I → V := ![1,1,1,1,1,1,5,0]

def sym (k i t : V) (l : I) : L := 3025^(5*k+C₁ l*i+C₂ l*t).val

def Outcome (b : Disk) (k i t : V) : Prop :=
  (b = .axis → k = 0) ∧ i = 0 ∧ t = 0

def raw (b : Disk) (x : L) (l : I) : L :=
  (1 - D l*x)^3940 * (H b (D l)^6)^3940

def inf (b : Disk) (l : I) : L := D l ^ 3940 * (H b (D l)^6)^3940

private abbrev matchVal (a b : L) : Prop := a = 0 ∨ b = 0 ∨ a = b

private abbrev filterRows (r : I → L) : Prop :=
  matchVal (r 0) (r 1) ∧ matchVal (r 0) (r 2) ∧ matchVal (r 0) (r 3) ∧
  matchVal (r 0) (r 4) ∧ matchVal (r 0) (r 5) ∧ matchVal (r 1) (r 2)

private theorem rows : ∀ k i t : V, let r := sym k i t
    r 0 = r 1 ∧ r 0 = r 2 ∧ r 0 = r 3 ∧ r 0 = r 4 ∧ r 0 = r 5 ∧
    (r 0 = r 6 → r 0 = r 7 → (r 0 = 1 → k = 0) ∧ i = 0 ∧ t = 0) := by
  decide +kernel

/-- Compute the character using two natural powers with reduction in between. -/
private def digit (n : ℕ) (l : I) : ℕ :=
  (((1 + (-D l).val * n) % 27581)^20 % 27581)^197 % 27581

private def probe (b : Disk) (n : ℕ) (l : I) : L :=
  ((digit n l * ((H b (D l)^6)^3940).val : ℕ) : L)

private theorem probe_eq (b : Disk) (n : ℕ) : probe b n = raw b n := by
  funext l
  simp only [probe,digit,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_mod,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one,neg_mul,←sub_eq_add_neg]
  rw [←pow_mul (1-D l*(n:L))]
  rfl

private abbrev Valid (n : ℕ) : Prop :=
  (filterRows (probe .axis n) → (n:L) = 0) ∧
  (filterRows (probe .positive n) → (n:L) = 20686) ∧
  ¬ filterRows (probe .negative n)

private theorem blocks : ∀ q : Fin 28, ∀ d : Fin 1000, Valid (q.val*1000+d.val) := by
  intro q
  fin_cases q <;> decide +kernel

private theorem check (x : L) :
    (filterRows (raw .axis x) → x = 0) ∧
    (filterRows (raw .positive x) → x = 20686) ∧
    ¬ filterRows (raw .negative x) := by
  have bound : x.val < 27581 := x.val_lt
  have h := blocks ⟨x.val / 1000, by omega⟩ ⟨x.val % 1000, by omega⟩
  have hv : Valid x.val := by
    change Valid (x.val/1000*1000+x.val%1000) at h
    rwa [Nat.div_add_mod' x.val 1000] at h
  simpa only [Valid,probe_eq,ZMod.natCast_zmod_val] using hv

variable {k i t : V} {c : L} {r : I → L}

def Compatible (k i t : V) (c : L) (r : I → L) : Prop :=
  ∀ l, r l ≠ 0 → r l = c * sym k i t l

private theorem filters (h : Compatible k i t c r) : filterRows r := by
  obtain ⟨ha,hb,hd,he,hf,_⟩ := rows k i t
  have single (a b : I) (e : sym k i t a = sym k i t b) :
      matchVal (r a) (r b) := by
    by_cases x : r a = 0
    · exact .inl x
    by_cases y : r b = 0
    · exact .inr (.inl y)
    exact .inr (.inr (by rw [h a x,h b y,e]))
  exact ⟨single _ _ ha,single _ _ hb,single _ _ hd,single _ _ he,
    single _ _ hf,single _ _ (ha.symm.trans hb)⟩

private theorem constant {b : Disk} (h : Compatible k i t c r) {v : L}
    (nz : v ≠ 0) (hr : ∀ l, r l = v) (hc : b = .axis → c = 1 ∧ v = 1) :
    Outcome b k i t := by
  have e (l : I) : v = c * sym k i t l := by
    rw [←hr l]
    exact h l (by rw [hr]; exact nz)
  have nc : c ≠ 0 := (mul_ne_zero_iff.mp ((e 0) ▸ nz : c*sym k i t 0 ≠ 0)).1
  have same (l : I) : sym k i t 0 = sym k i t l :=
    mul_left_cancel₀ nc ((e 0).symm.trans (e l))
  obtain ⟨_,_,_,_,_,h4⟩ := rows k i t
  obtain ⟨hk,hrest⟩ := h4 (same 6) (same 7)
  refine ⟨fun ha => hk ?_,hrest⟩
  obtain ⟨h1,h2⟩ := hc ha
  simpa only [h1,h2,one_mul] using (e 0).symm

theorem finite {b : Disk} {x : L} (h : Compatible k i t c (raw b x))
    (hc : b = .axis → c = 1) : Outcome b k i t := by
  have hf := filters h
  cases b with
  | axis =>
    have e := (check x).1 hf
    exact constant h (v:=1) one_ne_zero (by simp [raw,e,H]) (fun h => ⟨hc h,rfl⟩)
  | positive =>
    rw [(check x).2.1 hf] at h
    exact constant h (v:=3025) (by decide) (by decide +kernel) (by simp)
  | negative => exact ((check x).2.2 hf).elim

theorem infinite {b : Disk} (h : Compatible k i t c (inf b)) :
    Outcome b k i t := by
  have hf := filters h
  cases b with
  | axis => exact ((by decide +kernel : ¬ filterRows (inf .axis)) hf).elim
  | positive => exact ((by decide +kernel : ¬ filterRows (inf .positive)) hf).elim
  | negative => exact constant h (v:=1) one_ne_zero (by decide +kernel) (by simp)

#print axioms finite
#print axioms infinite

end Proofs.Beal.Variable1379Sieve
