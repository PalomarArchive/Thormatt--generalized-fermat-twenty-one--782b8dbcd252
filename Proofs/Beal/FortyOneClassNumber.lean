module

public import Proofs.Beal.FortyOneEven
public import Proofs.Beal.FortyOneBernoulli
public import Proofs.Beal.FortyOneRegulator
public import Proofs.Beal.FortyOneClassBound
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.Tactic

/-! # The seven-part of the class number of ℚ(ζ₂₈₇)

The even character correction contributes 96000 and the orbit cofactor
contributes 120. Dividing the odd product coefficient by their ratio 800
gives the multiplier of the orbit index in the class number.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneClassNumber

open Finset NumberField FortyOneParity
open FortyOneZeta (Character primitiveL E residue_magnitude)
open FortyOneOrbitUnits (orbitUnits index_prime_to_seven)
open FortyOneCorrection (correctedLog)
open FortyOneBernoulli (oddFactor odd_product)
open FortyOneRegulator (even_product)
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option exponentiation.threshold 512

def multiplier : ℕ := 47133914140538032966136969732099490521389

/-- The field constants in the analytic class number formula. -/
theorem field_data : InfinitePlace.nrRealPlaces E = 0 ∧ InfinitePlace.nrComplexPlaces E = 120 ∧
    NumberField.Units.torsionOrder E = 574 ∧ (discr E).natAbs = 7^200 * 41^234 := by
  refine ⟨IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero E (by decide : 2 < 287),
    (IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 287 E).trans (by decide),
    (IsCyclotomicExtension.Rat.torsionOrder_eq (n := 287) (K := E)).trans (by decide), ?_⟩
  exact (IsCyclotomicExtension.Rat.natAbs_discr 287 E).trans (by decide +kernel)

theorem primitive_even_product :
    (∏ χ ∈ evenChars, ‖primitiveLog χ‖) =
      NumberField.Units.regulator E * (orbitUnits.index : ℝ) / 800 := by
  have eq : (∏ χ ∈ evenChars, ‖correctedLog χ‖) =
      120 * NumberField.Units.regulator E * (orbitUnits.index : ℝ) := even_product
  rw [FortyOneEven.full_product] at eq
  linarith only [eq]

private def expectedProduct : ℝ :=
  (2 * Real.pi)^120 * NumberField.Units.regulator E * (multiplier * orbitUnits.index : ℕ) /
    (574 * Real.sqrt (7^200 * 41^234))

/-- The class number is an explicit integer multiple of the orbit index. -/
theorem class_number_formula : classNumber E = multiplier * orbitUnits.index := by
  have values : (∏ χ ∈ univ.erase (1 : Character), ‖primitiveL χ 1‖) = expectedProduct := by
    have eq := parity_product
    rw [odd_product, primitive_even_product,
      show oddFactor = 800 * multiplier by decide] at eq
    unfold expectedProduct
    push_cast at eq ⊢
    apply (eq_div_iff (show (574:ℝ) * Real.sqrt (7^200 * 41^234) ≠ 0 by positivity)).mpr
    rw [mul_pow]
    linear_combination 574 * eq
  obtain ⟨realPlaces, complexPlaces, roots, discriminant⟩ := field_data
  have absDisc : |(discr E : ℝ)| = (7:ℝ)^200 * 41^234 := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast discriminant
  have residue := residue_magnitude.trans values
  rw [dedekindZeta_residue_def, realPlaces, complexPlaces, roots, absDisc, expectedProduct] at residue
  simp only [pow_zero, one_mul] at residue
  have pos := NumberField.Units.regulator_pos E
  have eq : (classNumber E : ℝ) = ((multiplier * orbitUnits.index : ℕ):ℝ) := by
    apply mul_left_cancel₀ (show (2 * Real.pi)^120 * NumberField.Units.regulator E ≠ 0 by positivity)
    exact (div_left_inj₀ (show (574:ℝ) * Real.sqrt (7^200 * 41^234) ≠ 0 by positivity)).mp residue
  exact_mod_cast eq

/-- Exactly one factor of seven divides the class number of the conductor-287 field. -/
theorem class_number_sevens : 7 ∣ classNumber E ∧ ¬49 ∣ classNumber E := by
  let k := multiplier / 7
  have split : multiplier = 7 * k := by decide
  rw [class_number_formula, split, mul_assoc]
  refine ⟨dvd_mul_right .., ?_⟩
  intro div
  rw [show 49 = 7 * 7 by decide] at div
  have seven := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7) div
  exact index_prime_to_seven (((by decide : Nat.Prime 7).dvd_mul.mp seven).resolve_left (by decide))

/-- There are no nontrivial ideal classes killed by seven and inverted by j. -/
theorem no_inverted_seven_classes : FortyOneClassBound.NoInvertedSevenClasses E :=
  FortyOneClassBound.criterion_of_not_dvd E class_number_sevens.2

#print axioms field_data
#print axioms primitive_even_product
#print axioms class_number_formula
#print axioms class_number_sevens
#print axioms no_inverted_seven_classes

end
end Proofs.Beal.FortyOneClassNumber
