module

public import Proofs.Beal.Variable77Even
public import Proofs.Beal.Variable77Bernoulli
public import Proofs.Beal.Variable77Regulator
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.Tactic

/-! # The seven-part of the class number of ℚ(ζ₇₇)

The even Euler factors contribute 15 and the regulator cofactor is 30.
Their ratio cancels the denominator two of the odd multiplier.
-/

@[expose] public section
namespace Proofs.Beal.Variable77ClassNumber

open Finset NumberField Variable77Parity
open Variable77Zeta (Character primitiveL E residue_magnitude)
open Variable77OrbitUnits (orbitUnits index_prime_to_seven)
open Variable77Correction (orbitLog)
open Variable77Bernoulli (oddFactor odd_product)
open Variable77Regulator (even_product)
open scoped Classical
noncomputable section
set_option maxRecDepth 3000
set_option exponentiation.threshold 512

abbrev multiplier := oddFactor

/-- The field constants in the analytic class number formula. -/
theorem field_data : InfinitePlace.nrRealPlaces E = 0 ∧ InfinitePlace.nrComplexPlaces E = 30 ∧
    NumberField.Units.torsionOrder E = 154 ∧ (discr E).natAbs = 7^50 * 11^54 := by
  refine ⟨IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero E (by decide : 2 < 77),
    (IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 77 E).trans (by decide),
    (IsCyclotomicExtension.Rat.torsionOrder_eq (n := 77) (K := E)).trans (by decide), ?_⟩
  exact (IsCyclotomicExtension.Rat.natAbs_discr 77 E).trans (by decide +kernel)

theorem primitive_even_product :
    (∏ χ ∈ evenChars, ‖primitiveLog χ‖) =
      2 * NumberField.Units.regulator E * (orbitUnits.index : ℝ) := by
  have eq : (∏ χ ∈ evenChars, ‖orbitLog χ‖) =
      30 * NumberField.Units.regulator E * (orbitUnits.index : ℝ) := even_product
  rw [Variable77Even.full_product] at eq
  linarith only [eq]

private def expectedProduct : ℝ :=
  (2 * Real.pi)^30 * NumberField.Units.regulator E * (multiplier * orbitUnits.index : ℕ) /
    (154 * Real.sqrt (7^50 * 11^54))

/-- The class number is an explicit integer multiple of the orbit index. -/
theorem class_number_formula : classNumber E = multiplier * orbitUnits.index := by
  have values : (∏ χ ∈ univ.erase (1 : Character), ‖primitiveL χ 1‖) = expectedProduct := by
    have eq := parity_product
    rw [odd_product, primitive_even_product] at eq
    unfold expectedProduct
    push_cast at eq ⊢
    apply (eq_div_iff (show (154:ℝ) * Real.sqrt (7^50 * 11^54) ≠ 0 by positivity)).mpr
    rw [mul_pow]
    unfold multiplier
    linear_combination 154 * eq
  obtain ⟨realPlaces, complexPlaces, roots, discriminant⟩ := field_data
  have absDisc : |(discr E : ℝ)| = (7:ℝ)^50 * 11^54 := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast discriminant
  have residue := residue_magnitude.trans values
  rw [dedekindZeta_residue_def, realPlaces, complexPlaces, roots, absDisc, expectedProduct] at residue
  simp only [pow_zero, one_mul] at residue
  have pos := NumberField.Units.regulator_pos E
  have eq : (classNumber E : ℝ) = ((multiplier * orbitUnits.index : ℕ):ℝ) := by
    apply mul_left_cancel₀ (show (2 * Real.pi)^30 * NumberField.Units.regulator E ≠ 0 by positivity)
    exact (div_left_inj₀ (show (154:ℝ) * Real.sqrt (7^50 * 11^54) ≠ 0 by positivity)).mp residue
  exact_mod_cast eq

/-- The conductor-77 field has trivial seven-primary class group. -/
theorem class_number_sevens : ¬7 ∣ classNumber (CyclotomicField 77 ℚ) := by
  change ¬7 ∣ classNumber E
  rw [class_number_formula]
  intro h
  exact index_prime_to_seven (((by decide : Nat.Prime 7).dvd_mul.mp h).resolve_left (by decide))

#print axioms field_data
#print axioms primitive_even_product
#print axioms class_number_formula
#print axioms class_number_sevens

end
end Proofs.Beal.Variable77ClassNumber
