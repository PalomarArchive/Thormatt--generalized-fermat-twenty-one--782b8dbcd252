module

public import Proofs.Beal.Variable497Correction
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Tactic

/-! # Product of the even correction factors at conductor 497

The two factors at 7 use a primitive cube root.
The remaining 34 factors come from the nontrivial 35th roots.
-/

@[expose] public section
namespace Proofs.Beal.Variable497Even

open Finset DirichletCharacter Variable497Parity
open Variable497Zeta (Character)
open Variable497Correction (extra correctedLog full_eq)
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

private abbrev Block := Multiset (ℕ × ℕ)
private abbrev Slots := Block × Multiset ℕ

private def slots (p : Parameter) : Slots :=
  if (p.1.val + p.2.val) % 2 = 0 then
    if level p = 7 then ({(exponent p 71, exponent p 5)}, 0)
    else if level p = 71 then (0, {exponent p 7}) else 0
  else 0

private def block (m : ℂ) (s : Block) : ℂ :=
  (s.map (fun ij => 1-characterRoot^ij.1 + m*(characterRoot^ij.2-1))).prod

private def evaluate (s : Slots) : ℂ := block 70 s.1 * (s.2.map (fun n => 1-characterRoot^n)).prod

private theorem term (χ : Character) :
    (if χ ≠ 1 ∧ χ.Even then extra χ else 1) = evaluate (slots (parameter χ)) := by
  by_cases he : χ.Even
  · have parity := (even_iff χ).mp he
    by_cases hn : χ = 1
    · subst χ
      simp [slots, parity, ←conductor_eq, conductor_one, evaluate, block]
    · simp only [hn, ne_eq, not_false_eq_true, he, and_self, ite_true, slots, parity, ←conductor_eq]
      unfold extra
      split_ifs with hd hf
      · have x := primitive_value χ (a:=71) (by decide) (by rw [hd]; decide)
        have y := primitive_value χ (a:=5) (by decide) (by rw [hd]; decide)
        simpa [evaluate, block] using congrArg₂ (fun a b : ℂ => 1-a+70*(b-1)) x y
      · have x := primitive_value χ (a:=7) (by decide) (by rw [hf]; decide)
        simpa [evaluate, block] using congrArg (fun a : ℂ => 1-a) x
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

private theorem factors (k m : ℕ) (h : IsPrimitiveRoot (characterRoot^k) (m+1)) :
    ((List.range m).map (fun i => 1-characterRoot^(k*(i+1)))).prod = (m:ℂ)+1 := by
  rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  simpa only [pow_mul] using h.prod_one_sub_pow_eq_order

private def seven : Block := {(0,140),(0,70)}

private theorem level7 : block 70 seven = 14700 := by
  have n : characterRoot^70 ≠ 1 := fun eq =>
    (by decide : ¬210 ∣ 70) (root_order.dvd_of_pow_eq_one _ eq)
  have q : characterRoot^140 + characterRoot^70 + 1 = 0 := by
    have e : (characterRoot^70 - 1) * (characterRoot^140 + characterRoot^70 + 1) = 0 := by
      linear_combination root_order.pow_eq_one
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr n)
  simp [block,seven]
  linear_combination 4900 * root_order.pow_eq_one - 4900*q

theorem extra_product_complex : (∏ χ ∈ evenChars, extra χ) = 514500 := by
  have cert : (∑ p : Parameter, slots p) =
      (seven, ((List.range 34).map fun i => 6*(i+1) : Multiset ℕ)) := by decide +kernel
  have prime := factors 6 34 (root_order.pow_of_dvd (by decide : 6 ≠ 0) (by decide))
  rw [evenChars, Finset.prod_filter]
  simp_rw [term]
  rw [parameter.prod_comp (fun p => evaluate (slots p)), pooled, cert]
  simp [evaluate, level7, List.map_map, Function.comp_def, prime]
  norm_num

theorem extra_product : (∏ χ ∈ evenChars, ‖extra χ‖) = 514500 := by
  rw [←norm_prod, extra_product_complex]
  norm_num

theorem full_product :
    (∏ χ ∈ evenChars, ‖correctedLog χ‖) =
      514500 * ∏ χ ∈ evenChars, ‖primitiveLog χ‖ := by
  rw [←extra_product, ←prod_mul_distrib]
  apply prod_congr rfl
  intro χ h
  rw [full_eq χ (mem_filter.mp h).2.1, norm_mul]

#print axioms extra_product_complex
#print axioms extra_product
#print axioms full_product

end
end Proofs.Beal.Variable497Even
