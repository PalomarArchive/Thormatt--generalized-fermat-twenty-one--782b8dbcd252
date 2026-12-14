module

public import Proofs.Beal.VariableR203Correction
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Tactic

/-! # The corrected even product for all characters modulo 203

The two conductor-seven terms use the two nontrivial cube roots.
At conductor 29 the value x at 15 ranges over the nontrivial 14th roots.
Since 15² = −7 modulo 29 and the characters are even, the two-term
correction is (x−1)(11−x).
-/

@[expose] public section
namespace Proofs.Beal.VariableR203Even
open Finset DirichletCharacter VariableR203Parity
open VariableR203Zeta (Character)
open VariableR203Correction (extra correctedLog full_eq)
open scoped Classical
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 2048

private abbrev Block := Multiset (ℕ × ℕ)
private abbrev Slots := Block × Block

private def slots (p : Parameter) : Slots :=
  if (p.1.val + p.2.val) % 2 = 0 then
    if level p = 7 then ({(exponent p 29, exponent p 5)}, 0)
    else if level p = 29 then (0, {(exponent p 7, exponent p 15)}) else 0
  else 0

private def block (m : ℂ) (s : Block) : ℂ :=
  (s.map (fun ij => 1-characterRoot^ij.1 + m*(characterRoot^ij.2-1))).prod

private def evaluate (s : Slots) : ℂ := block 28 s.1 * block 12 s.2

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
      · have x := primitive_value χ (a:=29) (by decide) (by rw [hd]; decide)
        have y := primitive_value χ (a:=5) (by decide) (by rw [hd]; decide)
        simpa [evaluate, block] using congrArg₂ (fun a b : ℂ => 1-a+28*(b-1)) x y
      · have x := primitive_value χ (a:=7) (by decide) (by rw [hf]; decide)
        have y := primitive_value χ (a:=15) (by decide) (by rw [hf]; decide)
        simpa [evaluate, block] using congrArg₂ (fun a b : ℂ => 1-a+12*(b-1)) x y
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

private def seven : Block := {(0,56),(0,28)}

private theorem level7 : block 28 seven = 2352 := by
  have n : characterRoot^28 ≠ 1 := fun eq =>
    (by decide : ¬84 ∣ 28) (root_order.dvd_of_pow_eq_one _ eq)
  have q : characterRoot^56 + characterRoot^28 + 1 = 0 := by
    have e : (characterRoot^28 - 1) * (characterRoot^56 + characterRoot^28 + 1) = 0 := by
      linear_combination root_order.pow_eq_one
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr n)
  simp [block,seven]
  linear_combination 784 * root_order.pow_eq_one - 784*q

private def direct : Block :=
  (List.range 13).map fun i => ((12*(i+1))%84,6*(i+1))

private theorem cert : (∑ p : Parameter, slots p) = (seven,direct) := by decide +kernel

private theorem range_block (n : ℕ) (f : ℕ → ℕ × ℕ) :
    block 12 ((List.range n).map f) =
      ∏ i ∈ range n, (1-characterRoot^(f i).1 + 12*(characterRoot^(f i).2-1)) := by
  simp only [block,Multiset.map_coe,List.map_map,Multiset.prod_coe,Function.comp_def]
  rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range]

private theorem small_root : IsPrimitiveRoot (characterRoot^6) 14 :=
  root_order.pow_of_dvd (by decide : 6 ≠ 0) (by decide)

private theorem scaled_product :
    (∏ i ∈ range 13, ((11:ℂ) - (characterRoot^6)^(i+1))) = 37974983358324 := by
  have h := X_pow_sub_C_eq_prod small_root (by decide) (show (1:ℂ)^14 = 1 by simp)
  apply_fun Polynomial.eval 11 at h
  simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_prod,mul_one] at h
  rw [show 14 = 13+1 by rfl,prod_range_succ',pow_zero] at h
  linear_combination -h / 10

private theorem direct_prod : block 12 direct = -531649767016536 := by
  rw [direct, range_block]
  calc
    _ = ∏ i ∈ range 13, (-1:ℂ) * (1-(characterRoot^6)^(i+1)) *
        (11-(characterRoot^6)^(i+1)) := by
      apply prod_congr rfl
      intro i _
      dsimp only
      have periodic (k : ℕ) : characterRoot^(k%84) = characterRoot^k := by
        rw [root_order.eq_orderOf,pow_mod_orderOf]
      rw [periodic,show 12*(i+1)=6*(i+1)*2 by ring,pow_mul,pow_mul]
      ring
    _ = _ := by
      rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_range,scaled_product,
        (show IsPrimitiveRoot (characterRoot^6) (13+1) from small_root).prod_one_sub_pow_eq_order]
      norm_num

def evenFactor : ℕ := 1250440252022892672

theorem extra_product_complex : (∏ χ ∈ evenChars, extra χ) = -(evenFactor : ℂ) := by
  rw [evenChars,prod_filter]
  simp_rw [term]
  rw [parameter.prod_comp (fun p => evaluate (slots p)),pooled,cert]
  change block 28 seven * block 12 direct = _
  rw [level7,direct_prod]
  norm_num [evenFactor]

theorem extra_product : (∏ χ ∈ evenChars, ‖extra χ‖) = (evenFactor : ℝ) := by
  rw [←norm_prod, extra_product_complex,norm_neg,Complex.norm_natCast]

theorem full_product :
    (∏ χ ∈ evenChars, ‖correctedLog χ‖) =
      (evenFactor : ℝ) * ∏ χ ∈ evenChars, ‖primitiveLog χ‖ := by
  rw [←extra_product, ←prod_mul_distrib]
  apply prod_congr rfl
  intro χ h
  rw [full_eq χ (mem_filter.mp h).2.1, norm_mul]

#print axioms extra_product_complex
#print axioms extra_product
#print axioms full_product
end
end Proofs.Beal.VariableR203Even
