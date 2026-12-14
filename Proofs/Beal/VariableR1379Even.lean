module

public import Proofs.Beal.VariableR1379Correction
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Tactic

/-! # The corrected even product for all characters modulo 1379

The two conductor-seven terms use the two nontrivial cube roots.
At conductor 197 the value at 99 ranges over the nontrivial 98th roots.
Its 49th power gives the sign relating the two character values in
the correction, since 7 is 2^146 and 99 is 2^195 modulo 197.
-/

@[expose] public section
namespace Proofs.Beal.VariableR1379Even
open Finset DirichletCharacter VariableR1379Parity
open VariableR1379Zeta (Character)
open VariableR1379Correction (extra correctedLog full_eq)
open scoped Classical
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 2048

private abbrev Block := Multiset (ℕ × ℕ)
private abbrev Slots := Block × Block

private def slots (p : Parameter) : Slots :=
  if (p.1.val + p.2.val) % 2 = 0 then
    if level p = 7 then ({(exponent p 197, exponent p 5)}, 0)
    else if level p = 197 then (0, {(exponent p 7, exponent p 99)}) else 0
  else 0

private def block (m : ℂ) (s : Block) : ℂ :=
  (s.map (fun ij => 1-characterRoot^ij.1 + m*(characterRoot^ij.2-1))).prod

private def evaluate (s : Slots) : ℂ := block 196 s.1 * block 6 s.2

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
      · have x := primitive_value χ (a:=197) (by decide) (by rw [hd]; decide)
        have y := primitive_value χ (a:=5) (by decide) (by rw [hd]; decide)
        simpa [evaluate, block] using congrArg₂ (fun a b : ℂ => 1-a+196*(b-1)) x y
      · have x := primitive_value χ (a:=7) (by decide) (by rw [hf]; decide)
        have y := primitive_value χ (a:=99) (by decide) (by rw [hf]; decide)
        simpa [evaluate, block] using congrArg₂ (fun a b : ℂ => 1-a+6*(b-1)) x y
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



private def seven : Block := {(0,392),(0,196)}

private theorem level7 : block 196 seven = 115248 := by
  have n : characterRoot^196 ≠ 1 := fun eq =>
    (by decide : ¬588 ∣ 196) (root_order.dvd_of_pow_eq_one _ eq)
  have q : characterRoot^392 + characterRoot^196 + 1 = 0 := by
    have e : (characterRoot^196 - 1) * (characterRoot^392 + characterRoot^196 + 1) = 0 := by
      linear_combination root_order.pow_eq_one
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr n)
  simp [block,seven]
  linear_combination 38416 * root_order.pow_eq_one - 38416*q

private def direct : Block :=
  (List.range 48).map fun i => (12*(i+1),12*(i+1))

private def opposite : Block :=
  (List.range 49).map fun i => ((12*i+6+294)%588,12*i+6)

private theorem cert : (∑ p : Parameter, slots p) = (seven,direct+opposite) := by
  decide +kernel

private theorem range_block (n : ℕ) (f : ℕ → ℕ × ℕ) :
    block 6 ((List.range n).map f) =
      ∏ i ∈ range n, (1-characterRoot^(f i).1 + 6*(characterRoot^(f i).2-1)) := by
  simp only [block,Multiset.map_coe,List.map_map,Multiset.prod_coe,Function.comp_def]
  rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range]

private theorem small_root : IsPrimitiveRoot (characterRoot^12) 49 :=
  root_order.pow_of_dvd (by decide : 12 ≠ 0) (by decide)

private theorem direct_prod : block 6 direct = 5^48*49 := by
  rw [direct, range_block]
  calc
    _ = ∏ i ∈ range 48, (-5 : ℂ) * (1-(characterRoot^12)^(i+1)) := by
      apply prod_congr rfl
      intro i _
      dsimp only
      rw [pow_mul]
      ring
    _ = _ := by
      rw [prod_mul_distrib,prod_const,card_range,
        (show IsPrimitiveRoot (characterRoot^12) (48+1) from small_root).prod_one_sub_pow_eq_order]
      norm_num

private theorem scaled_product :
    (∏ i ∈ range 49, ((5:ℂ) - (characterRoot^12)^i * (7*characterRoot^6))) =
      5^49+7^49 := by
  have ht : (7*characterRoot^6)^49 = -(7:ℂ)^49 := by
    rw [mul_pow, ← pow_mul, show 6*49 = 294 by decide, half_power]
    ring
  have h := X_pow_sub_C_eq_prod small_root (by decide) ht
  apply_fun Polynomial.eval 5 at h
  simpa only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_prod,sub_neg_eq_add] using h.symm

private theorem opposite_prod : block 6 opposite = -(5^49+7^49) := by
  rw [opposite, range_block]
  calc
    _ = ∏ i ∈ range 49, (-1 : ℂ) * (5-(characterRoot^12)^i * (7*characterRoot^6)) := by
      apply prod_congr rfl
      intro i _
      dsimp only
      have periodic (k : ℕ) : characterRoot^(k%588) = characterRoot^k := by
        rw [root_order.eq_orderOf,pow_mod_orderOf]
      rw [periodic,pow_add,half_power,pow_add,pow_mul]
      ring
    _ = _ := by
      rw [prod_mul_distrib,prod_const,card_range,scaled_product]
      norm_num

def evenFactor : ℕ :=
  5154584652298316416519308098614528237306406890866128378547728061676025390625000000

theorem extra_product_complex : (∏ χ ∈ evenChars, extra χ) = -(evenFactor : ℂ) := by
  have plus : block 6 (direct + opposite) = block 6 direct * block 6 opposite := by
    simp only [block, Multiset.map_add, Multiset.prod_add]
  rw [evenChars,prod_filter]
  simp_rw [term]
  rw [parameter.prod_comp (fun p => evaluate (slots p)),pooled,cert]
  change block 196 seven * block 6 (direct+opposite) = _
  rw [plus,level7,direct_prod,opposite_prod]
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
end Proofs.Beal.VariableR1379Even
