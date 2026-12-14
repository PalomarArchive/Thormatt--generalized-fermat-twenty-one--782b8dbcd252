module

public import Proofs.Beal.Variable77Correction
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Tactic

/-! # Even character factors of conductor 77

The four nontrivial even characters of conductor eleven contribute 5.
The two nontrivial even characters of conductor 7 contribute 3.
All characters of conductor 77 have correction factor one.
-/

@[expose] public section
namespace Proofs.Beal.Variable77Even

open Finset DirichletCharacter Variable77Parity
open Variable77Zeta (Character)
open Variable77Correction (extra orbitLog full_eq)
open scoped Classical
noncomputable section

/-- Keep the exponents from the two proper conductors separate. -/
private def slots (p : Parameter) : Multiset ℕ × Multiset ℕ :=
  if (p.1.val + p.2.val) % 2 = 0 then
    if level p = 11 then ({exponent p 7}, 0)
    else if level p = 7 then (0, {exponent p 11}) else 0
  else 0

private def evaluate (s : Multiset ℕ × Multiset ℕ) : ℂ :=
  (s.1.map (fun n => 1-characterRoot^n)).prod *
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
      · have eq := primitive_value χ (a:=7) (by decide) (by rw [hd]; decide)
        rw [show (7:ZMod χ.conductor) = ((7:ℕ):ZMod χ.conductor) by norm_num, eq]
        simp [evaluate]
      · have eq := primitive_value χ (a:=11) (by decide) (by rw [hf]; decide)
        rw [show (11:ZMod χ.conductor) = ((11:ℕ):ZMod χ.conductor) by norm_num, eq]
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
    simp [evaluate]
    ring

private theorem factors (k m : ℕ) (h : IsPrimitiveRoot (characterRoot^k) (m+1)) :
    ((List.range m).map (fun i => 1-characterRoot^(k*(i+1)))).prod = (m:ℂ)+1 := by
  rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  simpa only [pow_mul] using h.prod_one_sub_pow_eq_order

/-- The product is a positive real number before taking magnitudes. -/
theorem extra_product_complex : (∏ χ ∈ evenChars, extra χ) = 15 := by
  have cert : (∑ p : Parameter, slots p) =
      (((List.range 4).map fun i => 6*(i+1) : Multiset ℕ),
       ((List.range 2).map fun i => 10*(i+1) : Multiset ℕ)) := by decide +kernel
  have eleven := factors 6 4 (root_order.pow_of_dvd (by decide : 6 ≠ 0) (by decide))
  have seven := factors 10 2 (root_order.pow_of_dvd (by decide : 10 ≠ 0) (by decide))
  rw [evenChars, Finset.prod_filter]
  simp_rw [term]
  rw [parameter.prod_comp (fun p => evaluate (slots p)), pooled, cert]
  simp [evaluate, List.map_map, Function.comp_def, eleven, seven]
  norm_num

theorem extra_product : (∏ χ ∈ evenChars, ‖extra χ‖) = 15 := by
  rw [←norm_prod, extra_product_complex]
  norm_num

/-- The ordinary orbit supplies all 29 primitive logarithms. -/
theorem full_product :
    (∏ χ ∈ evenChars, ‖orbitLog χ‖) = 15 * ∏ χ ∈ evenChars, ‖primitiveLog χ‖ := by
  rw [←extra_product, ←prod_mul_distrib]
  apply prod_congr rfl
  intro χ h
  rw [full_eq χ (mem_filter.mp h).2.1, norm_mul]

#print axioms extra_product_complex
#print axioms extra_product
#print axioms full_product

end
end Proofs.Beal.Variable77Even
