module

public import Proofs.Beal.Variable755Words
import Mathlib.Tactic

/-! # Reducing the folded equation to first differences

Convolution with one dual vector turns the logarithm into the
difference between the translates by 65 and 1. On each of the three
orbits of multiplication by 65 modulo sign, the resulting coefficient
vector has one common first difference.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Kernel
open VariableMatrix VariableUnits Variable755KernelData
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

abbrev R := Fin 151
abbrev F := ZMod 5
abbrev I := J 151

def D (a : R) : F := c.d a
def delta (a : R) : F := if a = 1 ∨ a = -1 then 1 else 0

def row (u : R → F) (e : Word 151 5) (r : F) (i : R) : F :=
  (∑ j : I, u (i*c.inv j) * e j) - u i * ((∑ j, e j) + r)

def Equations (e : Word 151 5) (r : F) : Prop :=
  ∀ i : I, ∑ j, VariableMatrix.entry 5 c.d c.inv i j * e j =
    r * ((c.d (index i):F) - c.d 1)

private theorem fold (e : Word 151 5) (r : F) (h : Equations e r) (i : I) :
    row D e r (index i) = row D e r 1 := by
  have hi := h i
  simp only [VariableMatrix.entry,column,Int.cast_sub,sub_mul,
    Finset.sum_sub_distrib,←Finset.mul_sum] at hi
  unfold row D
  simp only [one_mul] at hi ⊢
  linear_combination hi

theorem even_row (u : R → F) (e : Word 151 5) (r : F) (hu : ∀ i, u (-i) = u i)
    (i : R) : row u e r (-i) = row u e r i := by
  simp only [row,neg_mul,hu]

private theorem covered : ∀ i : R, i ≠ 0 → i = 1 ∨ i = -1 ∨
    ∃ j : I, i = index j ∨ i = -index j := by decide +kernel

theorem constant (e : Word 151 5) (r : F) (h : Equations e r) {i : R} (hi : i ≠ 0) :
    row D e r i = row D e r 1 := by
  have even := even_row D e r (by decide +kernel)
  rcases covered i hi with rfl|rfl|⟨j,he|he⟩
  · rfl
  · exact even 1
  · exact he.symm ▸ fold e r h j
  · rw [he,even,fold e r h]

theorem row_one (e : Word 151 5) (r : F) :
    row delta e r 1 = -((∑ j, e j) + r) := by
  have one : delta 1 = 1 := by decide
  have test : ∀ j : I, delta (c.inv j) = 0 := by decide +kernel
  simp only [row,test,zero_mul,Finset.sum_const_zero,one,one_mul,zero_sub]

theorem row_index (e : Word 151 5) (r : F) (i : I) :
    row delta e r (index i) = e i := by
  have zero : ∀ j : I, delta (index j) = 0 := by decide +kernel
  have test : ∀ j k : I, delta (index j*c.inv k) = if j=k then 1 else 0 := by
    decide +kernel
  simp [row,test,zero]

def W (k : Fin 75) : F :=
  ((181283624943767027911753431472082162709427390459793 / 5^k.val % 5 : ℕ) : F)

private theorem dual : ∀ i : R, ∑ k : Fin 75, W k * D (k.succ.castLE (by decide) * i)
    = delta (65*i) - delta i := by decide +kernel

theorem differences (e : Word 151 5) (r : F) (h : Equations e r) :
    ∃ s : F, ∀ i : R, i ≠ 0 → row delta e r (65*i) - row delta e r i = s := by
  let b (k : Fin 75) : R := k.succ.castLE (by decide)
  have nz : ∀ k : Fin 75, ∀ i : R, i ≠ 0 → b k*i ≠ 0 := by decide +kernel
  refine ⟨∑ k, W k * row D e r 1,?_⟩
  intro i hi
  have eq : (∑ k, W k * row D e r (b k*i)) = ∑ k, W k * row D e r 1 :=
    Finset.sum_congr rfl fun k _ => congrArg (W k * ·) (constant e r h (nz k i hi))
  rw [←eq]
  unfold row
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,←mul_assoc,←Finset.sum_mul]
  rw [Finset.sum_comm (f:=fun k j => W k * D (b k * i * c.inv j) * e j)]
  simp only [←Finset.sum_mul,mul_assoc (b _),b,dual,←mul_assoc (65:R),sub_mul,Finset.sum_sub_distrib]
  ring

#print axioms differences
#print axioms row_index
end
end Proofs.Beal.Variable755Kernel
