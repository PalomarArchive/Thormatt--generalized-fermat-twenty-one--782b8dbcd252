module

public import Proofs.Beal.FortyOneCorrection
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Tactic

/-! # Even character factors in the corrected orbit of conductor 287

The two nontrivial even characters of conductor seven contribute 40² · 3.
The nineteen even primitive characters of conductor 41 contribute 20.
All characters of conductor 287 have correction factor one.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneEven

open Finset DirichletCharacter FortyOneParity
open FortyOneZeta (Character)
open FortyOneCorrection (extra correctedLog full_eq)
open scoped Classical
noncomputable section

/-- Keep the exponents from the two proper conductors separate. -/
private def slots (p : Parameter) : Multiset ℕ × Multiset ℕ :=
  if (p.1.val + p.2.val) % 2 = 0 then
    if level p = 7 then ({exponent p 4}, 0)
    else if level p = 41 then (0, {exponent p 7}) else 0
  else 0

private def evaluate (s : Multiset ℕ × Multiset ℕ) : ℂ :=
  (-40)^s.1.card * (s.1.map (fun n => 1-characterRoot^n)).prod *
    (s.2.map (fun n => 1-characterRoot^n)).prod

private theorem term (χ : Character) :
    (if χ ≠ 1 ∧ χ.Even then extra χ else 1) = evaluate (slots (parameter χ)) := by
  by_cases he : χ.Even
  · have parity := (even_iff χ).mp he
    by_cases hn : χ = 1
    · subst χ
      simp [slots, parity, ←conductor_eq, conductor_one, evaluate]
    · simp only [hn, ne_eq, not_false_eq_true, he, and_self, ite_true, slots, parity, ←conductor_eq]
      unfold extra
      split_ifs with hd hf
      · have eq := primitive_value χ (a:=4) (by decide) (by rw [hd]; decide)
        rw [show (4:ZMod χ.conductor) = ((4:ℕ):ZMod χ.conductor) by norm_num, eq]
        simp [evaluate]
        ring
      · have eq := primitive_value χ (a:=7) (by decide) (by rw [hf]; decide)
        rw [show (7:ZMod χ.conductor) = ((7:ℕ):ZMod χ.conductor) by norm_num, eq]
        simp [evaluate]
      · simp [evaluate]
  · have parity := (even_iff χ).not.mp he
    simp [slots, parity, he, evaluate]

private theorem pooled (s : Finset Parameter) :
    (∏ p ∈ s, evaluate (slots p)) = evaluate (∑ p ∈ s, slots p) := by
  induction s using Finset.induction_on with
  | empty => simp [evaluate]
  | insert a s h ih =>
    rw [prod_insert h, sum_insert h, ih]
    simp [evaluate, pow_add]
    ring

private theorem factors (k m : ℕ) (h : IsPrimitiveRoot (characterRoot^k) (m+1)) :
    ((List.range m).map (fun i => 1-characterRoot^(k*(i+1)))).prod = (m:ℂ)+1 := by
  rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  simpa only [pow_mul] using h.prod_one_sub_pow_eq_order

/-- The product is a positive real number before taking magnitudes. -/
theorem extra_product_complex : (∏ χ ∈ evenChars, extra χ) = 96000 := by
  have cert : (∑ p : Parameter, slots p) =
      (((List.range 2).map fun i => 40*(i+1) : Multiset ℕ),
       ((List.range 19).map fun i => 6*(i+1) : Multiset ℕ)) := by decide +kernel
  have seven := factors 40 2 (root_order.pow_of_dvd (by decide : 40 ≠ 0) (by decide))
  have fortyOne := factors 6 19 (root_order.pow_of_dvd (by decide : 6 ≠ 0) (by decide))
  rw [evenChars, Finset.prod_filter]
  simp_rw [term]
  rw [parameter.prod_comp (fun p => evaluate (slots p)), pooled, cert]
  simp [evaluate, List.map_map, Function.comp_def, seven, fortyOne]
  norm_num

theorem extra_product : (∏ χ ∈ evenChars, ‖extra χ‖) = 96000 := by
  rw [←norm_prod, extra_product_complex]
  norm_num

/-- The corrected orbit supplies all 119 primitive logarithms. -/
theorem full_product :
    (∏ χ ∈ evenChars, ‖correctedLog χ‖) = 96000 * ∏ χ ∈ evenChars, ‖primitiveLog χ‖ := by
  rw [←extra_product, ←prod_mul_distrib]
  apply prod_congr rfl
  intro χ h
  rw [full_eq χ (mem_filter.mp h).2.1 (mem_filter.mp h).2.2, norm_mul]

#print axioms extra_product_complex
#print axioms extra_product
#print axioms full_product

end
end Proofs.Beal.FortyOneEven
