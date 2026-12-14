module

public import Proofs.Beal.Variable755LogValues
import Mathlib.Tactic

/-! # The even correction on the tame field of conductor 755

The quadratic character at 5 contributes −12. The two conjugate
even factors at 151 have product 39.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Even
open Finset DirichletCharacter Variable755Field Variable755Parity
open Variable755Correction (correctedLog)
open Variable755LogValues (extra full_eq)
open scoped Classical
noncomputable section

private abbrev Block := Multiset (ℕ × ℕ)
private abbrev Slots := Block × Block

private def slots (p : Parameter) : Slots :=
  if (p.1.val + p.2.val) % 2 = 0 then
    if level p = 5 then ({(exponent p 151, exponent p 3)}, 0)
    else if level p = 151 then (0, {(exponent p 5, exponent p 76)}) else 0
  else 0

private def block (m : ℂ) (s : Block) : ℂ :=
  (s.map (fun ij => 1-characterRoot^ij.1 + m*(characterRoot^ij.2-1))).prod

private def evaluate (s : Slots) : ℂ := block 6 s.1 * block 4 s.2

private theorem term (χ : Character) :
    (if χ.1 ≠ 1 ∧ χ.1.Even then extra χ else 1) = evaluate (slots (parameter χ)) := by
  by_cases he : χ.1.Even
  · have parity := (even_iff χ).mp he
    by_cases hn : χ.1 = 1
    · simp [slots, parity, hn, ←conductor_eq, conductor_one, evaluate, block]
    · simp only [hn, ne_eq, not_false_eq_true, he, and_self, ite_true, slots, parity, ←conductor_eq]
      unfold extra
      split_ifs with hd hf
      · have x := primitive_value χ (a:=151) (by decide) (by rw [hd]; decide)
        have y := primitive_value χ (a:=3) (by decide) (by rw [hd]; decide)
        simpa [evaluate, block] using congrArg₂ (fun a b : ℂ => 1-a+6*(b-1)) x y
      · have x := primitive_value χ (a:=5) (by decide) (by rw [hf]; decide)
        have y := primitive_value χ (a:=76) (by decide) (by rw [hf]; decide)
        simpa [evaluate, block] using congrArg₂ (fun a b : ℂ => 1-a+4*(b-1)) x y
      · simp [evaluate, block]
  · have parity := (even_iff χ).not.mp he
    simp [slots, parity, he, evaluate, block]

private theorem pooled (s : Finset Parameter) :
    (∏ p ∈ s, evaluate (slots p)) = evaluate (∑ p ∈ s, slots p) := by
  induction s using Finset.induction_on with
  | empty => simp [evaluate, block]
  | insert a s h ih =>
    rw [prod_insert h, sum_insert h, ih]
    simp [evaluate, block]
    ring


theorem extra_product_complex : (∏ χ ∈ evenChars, extra χ) = -468 := by
  have cert : (∑ p : Parameter, slots p) = ({(0,6)}, {(4,8),(8,4)}) := by decide +kernel
  have hn : characterRoot^4 ≠ 1 := fun h =>
    (by decide : ¬12 ∣ 4) (root_order.dvd_of_pow_eq_one _ h)
  have q : characterRoot^8 + characterRoot^4 + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination root_order.pow_eq_one
  rw [evenChars,prod_filter]
  simp_rw [term]
  rw [parameter.prod_comp (fun p => evaluate (slots p)),pooled,cert]
  simp [evaluate,block,half_power]
  linear_combination -300 * root_order.pow_eq_one + (48*(characterRoot^4+characterRoot^8)+60)*q

theorem extra_product : (∏ χ ∈ evenChars, ‖extra χ‖) = 468 := by
  rw [←norm_prod, extra_product_complex]
  norm_num

theorem full_product :
    (∏ χ ∈ evenChars, ‖correctedLog χ‖) =
      468 * ∏ χ ∈ evenChars, ‖primitiveLog χ‖ := by
  rw [←extra_product, ←prod_mul_distrib]
  apply prod_congr rfl
  intro χ h
  rw [full_eq χ (mem_filter.mp h).2.1, norm_mul]

#print axioms extra_product_complex
#print axioms extra_product
#print axioms full_product

end
end Proofs.Beal.Variable755Even
