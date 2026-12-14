module

public import Proofs.Beal.Variable187Even
public import Proofs.Beal.Variable187Bernoulli
public import Proofs.Beal.Variable187Regulator
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.Tactic

/-! # The eleven-part of the class number of ℚ(ζ₁₈₇)

The even Euler factors contribute 40 and the regulator cofactor is 80.
Their ratio cancels the denominator two of the odd multiplier.
-/

@[expose] public section
namespace Proofs.Beal.Variable187ClassNumber

open Finset NumberField Variable187Parity
open Variable187Zeta (Character primitiveL E residue_magnitude)
open Variable187OrbitUnits (orbitUnits index_prime_to_eleven)
open Variable187Correction (orbitLog)
open Variable187Bernoulli (oddFactor odd_product)
open Variable187Regulator (even_product)
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

abbrev multiplier := oddFactor

/-- The field constants in the analytic class number formula. -/
theorem field_data : InfinitePlace.nrRealPlaces E = 0 ∧ InfinitePlace.nrComplexPlaces E = 80 ∧
    NumberField.Units.torsionOrder E = 374 ∧ (discr E).natAbs = 11^144 * 17^150 := by
  refine ⟨IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero E (by decide : 2 < 187),
    (IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 187 E).trans (by decide),
    (IsCyclotomicExtension.Rat.torsionOrder_eq (n := 187) (K := E)).trans (by decide), ?_⟩
  exact (IsCyclotomicExtension.Rat.natAbs_discr 187 E).trans (by decide +kernel)

theorem primitive_even_product :
    (∏ χ ∈ evenChars, ‖primitiveLog χ‖) =
      2 * NumberField.Units.regulator E * (orbitUnits.index : ℝ) := by
  have eq : (∏ χ ∈ evenChars, ‖orbitLog χ‖) =
      80 * NumberField.Units.regulator E * (orbitUnits.index : ℝ) := even_product
  rw [Variable187Even.full_product] at eq
  linarith only [eq]

private def expectedProduct : ℝ :=
  (2 * Real.pi)^80 * NumberField.Units.regulator E * (multiplier * orbitUnits.index : ℕ) /
    (374 * Real.sqrt (11^144 * 17^150))

/-- The class number is an explicit integer multiple of the orbit index. -/
theorem class_number_formula : classNumber E = multiplier * orbitUnits.index := by
  have values : (∏ χ ∈ univ.erase (1 : Character), ‖primitiveL χ 1‖) = expectedProduct := by
    have eq := parity_product
    rw [odd_product, primitive_even_product] at eq
    unfold expectedProduct
    push_cast at eq ⊢
    apply (eq_div_iff (show (374:ℝ) * Real.sqrt (11^144 * 17^150) ≠ 0 by positivity)).mpr
    rw [mul_pow]
    unfold multiplier
    linear_combination 374 * eq
  obtain ⟨realPlaces, complexPlaces, roots, discriminant⟩ := field_data
  have absDisc : |(discr E : ℝ)| = (11:ℝ)^144 * 17^150 := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast discriminant
  have residue := residue_magnitude.trans values
  rw [dedekindZeta_residue_def, realPlaces, complexPlaces, roots, absDisc, expectedProduct] at residue
  simp only [pow_zero, one_mul] at residue
  have pos := NumberField.Units.regulator_pos E
  have eq : (classNumber E : ℝ) = ((multiplier * orbitUnits.index : ℕ):ℝ) := by
    apply mul_left_cancel₀ (show (2 * Real.pi)^80 * NumberField.Units.regulator E ≠ 0 by positivity)
    exact (div_left_inj₀ (show (374:ℝ) * Real.sqrt (11^144 * 17^150) ≠ 0 by positivity)).mp residue
  exact_mod_cast eq

/-- The conductor-187 field has trivial eleven-primary class group. -/
theorem class_number_elevens : ¬11 ∣ classNumber (CyclotomicField 187 ℚ) := by
  change ¬11 ∣ classNumber E
  rw [class_number_formula]
  intro h
  exact index_prime_to_eleven (((by decide : Nat.Prime 11).dvd_mul.mp h).resolve_left (by decide))

#print axioms field_data
#print axioms primitive_even_product
#print axioms class_number_formula
#print axioms class_number_elevens

end
end Proofs.Beal.Variable187ClassNumber
