module

public import Proofs.Beal.Variable221Even
public import Proofs.Beal.Variable221Bernoulli
public import Proofs.Beal.Variable221Regulator
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.Tactic

/-! # The class number of ℚ(ζ₂₂₁) is prime to thirteen

Dividing the even character correction by the orbit cofactor gives
1188514794700800 / 96 = 12380362444800. The normalized odd product
divided by this number is 465485911403761994595 / 2072.
-/

@[expose] public section
namespace Proofs.Beal.Variable221ClassNumber

open Finset NumberField Variable221Parity
open Variable221Zeta (Character primitiveL E residue_magnitude)
open Variable221OrbitUnits (orbitUnits index_prime_to_thirteen)
open Variable221Correction (correctedLog)
open Variable221Bernoulli (oddFactor odd_product)
open Variable221Regulator (even_product)
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option exponentiation.threshold 512

def multiplier : ℕ := 465485911403761994595

/-- The field constants in the analytic class number formula. -/
theorem field_data : InfinitePlace.nrRealPlaces E = 0 ∧ InfinitePlace.nrComplexPlaces E = 96 ∧
    NumberField.Units.torsionOrder E = 442 ∧ (discr E).natAbs = 13^176 * 17^180 := by
  refine ⟨IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero E (by decide : 2 < 221),
    (IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 221 E).trans (by decide),
    (IsCyclotomicExtension.Rat.torsionOrder_eq (n := 221) (K := E)).trans (by decide), ?_⟩
  exact (IsCyclotomicExtension.Rat.natAbs_discr 221 E).trans (by decide +kernel)

theorem primitive_even_product :
    (∏ χ ∈ evenChars, ‖primitiveLog χ‖) =
      NumberField.Units.regulator E * (orbitUnits.index : ℝ) / 12380362444800 := by
  have eq : (∏ χ ∈ evenChars, ‖correctedLog χ‖) =
      96 * NumberField.Units.regulator E * (orbitUnits.index : ℝ) := even_product
  rw [Variable221Even.full_product] at eq
  linarith only [eq]

private def expectedProduct : ℝ :=
  (2 * Real.pi)^96 * NumberField.Units.regulator E * (multiplier * orbitUnits.index : ℕ) /
    (442 * Real.sqrt (13^176 * 17^180))

/-- A denominator-cleared formula for the class number. -/
theorem class_number_formula : 2072 * classNumber E = multiplier * orbitUnits.index := by
  have values : 2072 * (∏ χ ∈ univ.erase (1 : Character), ‖primitiveL χ 1‖) = expectedProduct := by
    have eq := parity_product
    rw [odd_product, primitive_even_product,
      show oddFactor = 2781314814732931972645501248000 by decide] at eq
    unfold expectedProduct multiplier
    push_cast at eq ⊢
    apply (eq_div_iff (show (442:ℝ) * Real.sqrt (13^176 * 17^180) ≠ 0 by positivity)).mpr
    rw [mul_pow]
    linear_combination (2072 * 442) * eq
  obtain ⟨realPlaces, complexPlaces, roots, discriminant⟩ := field_data
  have absDisc : |(discr E : ℝ)| = (13:ℝ)^176 * 17^180 := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast discriminant
  have residue := (congrArg (fun t : ℝ => 2072 * t) residue_magnitude).trans values
  rw [dedekindZeta_residue_def, realPlaces, complexPlaces, roots, absDisc, expectedProduct] at residue
  simp only [pow_zero, one_mul] at residue
  have pos := NumberField.Units.regulator_pos E
  have eq : (2072:ℝ) * (classNumber E : ℝ) = ((multiplier * orbitUnits.index : ℕ):ℝ) := by
    apply mul_left_cancel₀ (show (2 * Real.pi)^96 * NumberField.Units.regulator E ≠ 0 by positivity)
    rw [← mul_div_assoc] at residue
    rw [← mul_assoc, mul_comm _ (2072:ℝ), mul_assoc (2072:ℝ)]
    exact (div_left_inj₀ (show (442:ℝ) * Real.sqrt (13^176 * 17^180) ≠ 0 by positivity)).mp residue
  exact_mod_cast eq

/-- The full class number has trivial thirteen-part. -/
theorem class_number_thirteens : ¬ 13 ∣ classNumber (CyclotomicField 221 ℚ) := by
  intro h
  have div : 13 ∣ 2072 * classNumber E := dvd_mul_of_dvd_right h 2072
  rw [class_number_formula] at div
  exact index_prime_to_thirteen
    (((by decide : Nat.Prime 13).dvd_mul.mp div).resolve_left (by decide))

/-- The threshold used by the four-place argument. -/
theorem class_bound : ¬ 13^4 ∣ classNumber E :=
  fun h => class_number_thirteens (dvd_trans (by decide : 13 ∣ 13^4) h)

#print axioms field_data
#print axioms primitive_even_product
#print axioms class_number_formula
#print axioms class_number_thirteens
#print axioms class_bound

end
end Proofs.Beal.Variable221ClassNumber
