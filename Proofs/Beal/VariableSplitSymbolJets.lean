module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! # Filtered rational jets for the projected primitive

Up to the cutoff N, a coefficient at index i has weight equal to its
p-adic order plus floor(i/h). The convention h = 0 recovers the
unweighted integral coefficient filtration. No infinite sums occur.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJets
open PowerSeries
noncomputable section
set_option maxHeartbeats 700000

abbrev S := PowerSeries ℚ

def D (f : S) : S := X * derivative f

theorem coeff_D (f : S) (n : ℕ) : coeff n (D f) = coeff n f * n := by
  cases n with
  | zero => simp [D]
  | succ n => rw [D,coeff_succ_X_mul,coeff_derivative,Nat.cast_succ]

theorem D_mul (f g : S) : D (f*g) = f * D g + g * D f := by
  rw [D,Derivation.leibniz,smul_eq_mul,smul_eq_mul,D,D]
  ring

theorem D_add (f g : S) : D (f+g) = D f + D g := by rw [D,map_add,mul_add,D,D]

theorem D_sub (f g : S) : D (f-g) = D f - D g := by rw [D,map_sub,mul_sub,D,D]

theorem D_two : D 2 = 0 := by rw [D,show (2:S) = 1+1 by norm_num,map_add,derivative_one]; simp

theorem D_sq (f : S) : D (f^2) = 2*f*D f := by rw [sq,D_mul]; ring

def At (p : ℕ) (e : ℤ) (x : ℚ) : Prop := x ≠ 0 → e ≤ padicValRat p x

variable {p h N : ℕ} {r s : ℤ} {x y : ℚ} {f g : S}

namespace At
theorem zero : At p r 0 := fun h => (h rfl).elim

theorem mono (hx : At p r x) (h : s ≤ r) : At p s x :=
  fun nx => h.trans (hx nx)

theorem neg (hx : At p r x) : At p r (-x) := by
  intro n
  rw [padicValRat.neg]
  exact hx (neg_ne_zero.mp n)

theorem nat (n : ℕ) : At p 0 n := by
  intro _
  rw [padicValRat.of_nat]
  positivity

theorem int (n : ℤ) : At p 0 n := by
  intro _
  rw [padicValRat.of_int]
  positivity

variable [Fact p.Prime]

theorem mul (hx : At p r x) (hy : At p s y) : At p (r+s) (x*y) := by
  intro n
  have a := left_ne_zero_of_mul n
  have b := right_ne_zero_of_mul n
  rw [padicValRat.mul a b]
  exact add_le_add (hx a) (hy b)

theorem add (hx : At p r x) (hy : At p r y) : At p r (x+y) := by
  by_cases nx : x = 0
  · rwa [nx,zero_add]
  by_cases ny : y = 0
  · rwa [ny,add_zero]
  exact fun n => (le_min (hx nx) (hy ny)).trans (padicValRat.min_le_padicValRat_add n)

theorem sub (hx : At p r x) (hy : At p r y) : At p r (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem sum {ι : Type*} (a : Finset ι) (w : ι → ℚ)
    (hw : ∀ i ∈ a, At p r (w i)) : At p r (∑ i ∈ a, w i) := by
  classical
  induction a using Finset.induction_on with
  | empty => simpa using (zero (p:=p) (r:=r))
  | insert i a hi ih =>
    rw [Finset.sum_insert hi]
    exact (hw i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hw j (Finset.mem_insert_of_mem hj))

theorem prime : At p 1 p := fun _ => (padicValRat.self (Fact.out : p.Prime).one_lt).ge

theorem of_mul (hy : y ≠ 0) (hv : padicValRat p y ≤ s) (h : At p r (x*y)) :
    At p (r-s) x := by
  intro nx
  have w := h (mul_ne_zero nx hy)
  rw [padicValRat.mul nx hy] at w
  omega
end At

def Bound (p h N : ℕ) (r : ℤ) (f : S) : Prop :=
  ∀ j : ℕ, j ≤ N → At p (r - (j/h:ℕ)) (coeff j f)

namespace Bound
theorem plain (hf : Bound p 0 N r f) (j : ℕ) (hj : j ≤ N) :
    At p r (coeff j f) := by simpa using hf j hj

theorem of_plain (hf : ∀ j : ℕ, j ≤ N → At p r (coeff j f)) : Bound p 0 N r f := by
  intro j hj
  simpa using hf j hj

theorem weighted (hf : Bound p 0 N r f) : Bound p h N r f :=
  fun j hj => (hf.plain j hj).mono (sub_le_self _ (Int.natCast_nonneg _))

theorem mono (hf : Bound p h N r f) (e : s ≤ r) : Bound p h N s f :=
  fun j hj => (hf j hj).mono (by omega)

theorem const (hx : At p r x) : Bound p h N r (C x) := by
  intro j _
  rw [coeff_C]
  split
  · exact hx.mono (sub_le_self _ (Int.natCast_nonneg _))
  · exact At.zero

theorem integer (n : ℤ) : Bound p h N 0 n := by
  simpa using (const (At.int n) (p:=p) (h:=h) (N:=N))

theorem two : Bound p h N 0 2 := by
  simpa using (integer 2 (p:=p) (h:=h) (N:=N))

theorem neg (hf : Bound p h N r f) : Bound p h N r (-f) := by
  intro j hj
  rw [map_neg]
  exact (hf j hj).neg

variable [Fact p.Prime]

theorem add (hf : Bound p h N r f) (hg : Bound p h N r g) : Bound p h N r (f+g) := by
  intro j hj
  rw [map_add]
  exact (hf j hj).add (hg j hj)

theorem sub (hf : Bound p h N r f) (hg : Bound p h N r g) : Bound p h N r (f-g) := by
  intro j hj
  rw [map_sub]
  exact (hf j hj).sub (hg j hj)

theorem mul (hf : Bound p h N r f) (hg : Bound p h N s g) :
    Bound p h N (r+s) (f*g) := by
  intro j hj
  rw [coeff_mul]
  apply At.sum
  rintro ⟨a,b⟩ hab
  change (a,b) ∈ Finset.antidiagonal j at hab
  have e : a+b = j := Finset.mem_antidiagonal.mp hab
  subst j
  have uv : a/h + b/h ≤ (a+b)/h := Nat.div_add_div_le_add_div
  exact ((hf a (by omega)).mul (hg b (by omega))).mono (by omega)

theorem prod (hf : Bound p h N r f) (hg : Bound p h N s g) {t : ℤ} (le : t ≤ r+s) :
    Bound p h N t (f*g) := (hf.mul hg).mono le

theorem twice (hf : Bound p h N r f) : Bound p h N r (2*f) :=
  two.prod hf (by omega)

theorem sq (hf : Bound p h N r f) : Bound p h N (r+r) (f^2) := by
  rw [_root_.sq]
  exact hf.mul hf

theorem deriv (hf : Bound p h N r f) : Bound p h N r (D f) := by
  intro j hj
  rw [coeff_D]
  exact ((hf j hj).mul (At.nat j)).mono (by omega)
end Bound

#print axioms coeff_D
#print axioms Bound.deriv
#print axioms Bound.mul
end
end Proofs.Beal.VariableSplitSymbolJets
