module

public import Proofs.Beal.Variable91Even
public import Proofs.Beal.Variable91Bernoulli
public import Proofs.Beal.Variable91Regulator
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.Tactic

/-! # The seven-part of the class number of ℚ(ζ₉₁)

The even character correction contributes 2592 and the orbit cofactor
contributes 36. The quotient 26936 / 72 is 3367 / 9. Clear the factor
nine before testing divisibility by 7 and 49.
-/

@[expose] public section
namespace Proofs.Beal.Variable91ClassNumber

open Finset NumberField Variable91Parity
open Variable91Zeta (Character primitiveL E residue_magnitude)
open Variable91OrbitUnits (orbitUnits index_prime_to_seven)
open Variable91Correction (correctedLog)
open Variable91Bernoulli (oddFactor odd_product)
open Variable91Regulator (even_product)
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option exponentiation.threshold 512

def multiplier : ℕ := 3367

/-- The field constants in the analytic class number formula. -/
theorem field_data : InfinitePlace.nrRealPlaces E = 0 ∧ InfinitePlace.nrComplexPlaces E = 36 ∧
    NumberField.Units.torsionOrder E = 182 ∧ (discr E).natAbs = 7^60 * 13^66 := by
  refine ⟨IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero E (by decide : 2 < 91),
    (IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 91 E).trans (by decide),
    (IsCyclotomicExtension.Rat.torsionOrder_eq (n := 91) (K := E)).trans (by decide), ?_⟩
  exact (IsCyclotomicExtension.Rat.natAbs_discr 91 E).trans (by decide +kernel)

theorem primitive_even_product :
    (∏ χ ∈ evenChars, ‖primitiveLog χ‖) =
      NumberField.Units.regulator E * (orbitUnits.index : ℝ) / 72 := by
  have eq : (∏ χ ∈ evenChars, ‖correctedLog χ‖) =
      36 * NumberField.Units.regulator E * (orbitUnits.index : ℝ) := even_product
  rw [Variable91Even.full_product] at eq
  linarith only [eq]

private def expectedProduct : ℝ :=
  (2 * Real.pi)^36 * NumberField.Units.regulator E * (multiplier * orbitUnits.index : ℕ) /
    (182 * Real.sqrt (7^60 * 13^66))

/-- A denominator-cleared formula for the class number. -/
theorem class_number_formula : 9 * classNumber E = multiplier * orbitUnits.index := by
  have values : 9 * (∏ χ ∈ univ.erase (1 : Character), ‖primitiveL χ 1‖) = expectedProduct := by
    have eq := parity_product
    rw [odd_product, primitive_even_product,
      show oddFactor = 8 * multiplier by decide] at eq
    unfold expectedProduct
    push_cast at eq ⊢
    apply (eq_div_iff (show (182:ℝ) * Real.sqrt (7^60 * 13^66) ≠ 0 by positivity)).mpr
    rw [mul_pow]
    linear_combination (9 * 182) * eq
  obtain ⟨realPlaces, complexPlaces, roots, discriminant⟩ := field_data
  have absDisc : |(discr E : ℝ)| = (7:ℝ)^60 * 13^66 := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast discriminant
  have residue := (congrArg (fun t : ℝ => 9 * t) residue_magnitude).trans values
  rw [dedekindZeta_residue_def, realPlaces, complexPlaces, roots, absDisc, expectedProduct] at residue
  simp only [pow_zero, one_mul] at residue
  have pos := NumberField.Units.regulator_pos E
  have eq : (9:ℝ) * (classNumber E : ℝ) = ((multiplier * orbitUnits.index : ℕ):ℝ) := by
    apply mul_left_cancel₀ (show (2 * Real.pi)^36 * NumberField.Units.regulator E ≠ 0 by positivity)
    rw [← mul_div_assoc] at residue
    rw [← mul_assoc, mul_comm _ (9:ℝ), mul_assoc (9:ℝ)]
    exact (div_left_inj₀ (show (182:ℝ) * Real.sqrt (7^60 * 13^66) ≠ 0 by positivity)).mp residue
  exact_mod_cast eq

/-- Exactly one factor of seven divides the class number of the conductor-91 field. -/
theorem class_number_sevens : 7 ∣ classNumber E ∧ ¬49 ∣ classNumber E := by
  let k := multiplier / 7
  have split : multiplier = 7 * k := by decide
  have rel := class_number_formula
  rw [split, mul_assoc] at rel
  constructor
  · have h : 7 ∣ 9 * classNumber E := rel.symm ▸ dvd_mul_right ..
    exact ((by decide : Nat.Prime 7).dvd_mul.mp h).resolve_left (by decide)
  intro bad
  have div : 49 ∣ 9 * classNumber E := dvd_mul_of_dvd_right bad 9
  rw [rel] at div
  rw [show 49 = 7 * 7 by decide] at div
  have seven := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7) div
  exact index_prime_to_seven (((by decide : Nat.Prime 7).dvd_mul.mp seven).resolve_left (by decide))

#print axioms field_data
#print axioms primitive_even_product
#print axioms class_number_formula
#print axioms class_number_sevens

end
end Proofs.Beal.Variable91ClassNumber
