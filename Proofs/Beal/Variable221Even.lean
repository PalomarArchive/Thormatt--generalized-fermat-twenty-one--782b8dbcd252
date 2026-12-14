module

public import Proofs.Beal.Variable221Correction
import Mathlib.Tactic

/-! # Product of the even correction factors at conductor 221

The five nontrivial even characters at level 13 are indexed by powers
of a primitive sixth root. At level 17 the corresponding seven characters
use an eighth root. Keeping the two conductors separate reduces the
calculation to a quadratic relation and a fourth-power relation.
-/

@[expose] public section
namespace Proofs.Beal.Variable221Even

open Finset DirichletCharacter Variable221Parity
open Variable221Zeta (Character)
open Variable221Correction (extra correctedLog full_eq)
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

private abbrev Block := Multiset (ℕ × ℕ)
private abbrev Slots := Block × Block

private def slots (p : Parameter) : Slots :=
  if (p.1.val + p.2.val) % 2 = 0 then
    if level p = 13 then ({(exponent p 17, exponent p 7)}, 0)
    else if level p = 17 then (0, {(exponent p 13, exponent p 6)}) else 0
  else 0

private def block (m : ℂ) (s : Block) : ℂ :=
  (s.map (fun ij => 1-characterRoot^ij.1 + m*(characterRoot^ij.2-1))).prod

private def evaluate (s : Slots) : ℂ := block 16 s.1 * block 12 s.2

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
      · have x := primitive_value χ (a:=17) (by decide) (by rw [hd]; decide)
        have y := primitive_value χ (a:=7) (by decide) (by rw [hd]; decide)
        simpa [evaluate, block] using congrArg₂ (fun a b : ℂ => 1-a+16*(b-1)) x y
      · have x := primitive_value χ (a:=13) (by decide) (by rw [hf]; decide)
        have y := primitive_value χ (a:=6) (by decide) (by rw [hf]; decide)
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

private theorem quadratic : characterRoot^16 - characterRoot^8 + 1 = 0 := by
  have ne : characterRoot^8 ≠ -1 := by
    intro h
    have eq : characterRoot^16 = 1 := by rw [show 16=8*2 by decide, pow_mul, h]; norm_num
    exact (by decide : ¬48 ∣ 16) (root_order.dvd_of_pow_eq_one _ eq)
  have eq : (characterRoot^8+1)*(characterRoot^16 - characterRoot^8 + 1) = 0 := by
    linear_combination half_power
  exact (mul_eq_zero.mp eq).resolve_left (by intro h; apply ne; linear_combination h)

private def thirteen : Block := {(32,8), (16,16), (0,24), (32,32), (16,40)}
private def seventeen : Block := {(24,42), (0,36), (24,30), (0,24), (24,18), (0,12), (24,6)}

private theorem neg (n : ℕ) : characterRoot^(24+n) = -characterRoot^n := by
  rw [pow_add, half_power, neg_one_mul]

/-- Two conjugate pairs and the quadratic term. -/
private theorem level13 : block 16 thirteen = -5594400 := by
  have a : (17*characterRoot^8-15) * (-15-17*characterRoot^16) = 259 := by
    linear_combination 255 * quadratic - 289 * half_power
  have b : (15*characterRoot^16-15) * (-15*characterRoot^8-15) = 675 := by
    linear_combination -225 * quadratic - 225 * half_power
  have n32 : characterRoot^32 = -characterRoot^8 := neg 8
  have n40 : characterRoot^40 = -characterRoot^16 := neg 16
  simp [block, thirteen, half_power, n32, n40]
  rw [show (-5594400:ℂ) = 259 * 675 * (-32) by norm_num, ← a, ← b]
  ring

/-- The four odd powers of the eighth root and the three even ones. -/
private theorem level17 : block 12 seventeen = -212447232 := by
  have a : (12*characterRoot^6-10) * (-12*characterRoot^6-10) *
      (12*characterRoot^18-10) * (-12*characterRoot^18-10) = 30736 := by
    linear_combination (20736*(characterRoot^24-1)-14400*characterRoot^12) * half_power
  have b : (12*characterRoot^12-12) * (-12*characterRoot^12-12) * (-24) = -6912 := by
    linear_combination 3456 * half_power
  have n30 : characterRoot^30 = -characterRoot^6 := neg 6
  have n36 : characterRoot^36 = -characterRoot^12 := neg 12
  have n42 : characterRoot^42 = -characterRoot^18 := neg 18
  simp [block, seventeen, half_power, n30, n36, n42]
  rw [show (-212447232:ℂ) = 30736 * (-6912) by norm_num, ← a, ← b]
  ring

theorem extra_product_complex : (∏ χ ∈ evenChars, extra χ) = 1188514794700800 := by
  have cert : (∑ p : Parameter, slots p) = (thirteen, seventeen) := by decide +kernel
  rw [evenChars, Finset.prod_filter]
  simp_rw [term]
  rw [parameter.prod_comp (fun p => evaluate (slots p)), pooled, cert, evaluate]
  norm_num [level13, level17]

theorem extra_product : (∏ χ ∈ evenChars, ‖extra χ‖) = 1188514794700800 := by
  rw [←norm_prod, extra_product_complex]
  norm_num

theorem full_product :
    (∏ χ ∈ evenChars, ‖correctedLog χ‖) =
      1188514794700800 * ∏ χ ∈ evenChars, ‖primitiveLog χ‖ := by
  rw [←extra_product, ←prod_mul_distrib]
  apply prod_congr rfl
  intro χ h
  rw [full_eq χ (mem_filter.mp h).2.1, norm_mul]

#print axioms extra_product_complex
#print axioms extra_product
#print axioms full_product

end
end Proofs.Beal.Variable221Even
