module

public import Proofs.Beal.Variable497Even
public import Proofs.Beal.Variable497Bernoulli
public import Proofs.Beal.Variable497Regulator
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.Tactic

/-! # Denominator-cleared residue identity at conductor 497

Only the odd numerator and the index of the orbit remain on the right.
The even correction contributes 514500 / 210 = 2450.
-/

@[expose] public section
namespace Proofs.Beal.Variable497Formula
open Finset NumberField Variable497Parity Polynomial
open Variable497Zeta (Character primitiveL E residue_magnitude)
open Variable497OrbitUnits (orbitUnits)
open Variable497Correction (correctedLog)
open Variable497Bernoulli (num den odd_product)
open Variable497Regulator (even_product)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2000000

/-- The field constants in the analytic class number formula. -/
theorem field_data : InfinitePlace.nrRealPlaces E = 0 ∧ InfinitePlace.nrComplexPlaces E = 210 ∧
    NumberField.Units.torsionOrder E = 994 ∧ (discr E).natAbs = 7^350 * 71^414 := by
  refine ⟨IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero E (by decide : 2 < 497),
    (IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 497 E).trans (by decide),
    (IsCyclotomicExtension.Rat.torsionOrder_eq (n := 497) (K := E)).trans (by decide), ?_⟩
  exact (IsCyclotomicExtension.Rat.natAbs_discr 497 E).trans (by decide +kernel)

theorem primitive_even_product :
    (∏ χ ∈ evenChars, ‖primitiveLog χ‖) =
      NumberField.Units.regulator E * (orbitUnits.index : ℝ) / 2450 := by
  have eq : (∏ χ ∈ evenChars, ‖correctedLog χ‖) =
      210 * NumberField.Units.regulator E * (orbitUnits.index : ℝ) := even_product
  rw [Variable497Even.full_product] at eq
  linarith only [eq]

theorem class_number_formula :
    2450 * (den:ℝ) * 2^210 * (classNumber E:ℝ) =
      994 * ‖aeval characterRoot num‖ * (orbitUnits.index:ℝ) := by
  obtain ⟨realPlaces,complexPlaces,roots,discriminant⟩ := field_data
  have absDisc : |(discr E : ℝ)| = (7:ℝ)^350 * 71^414 := by
    rw [←Int.cast_abs,←Int.natCast_natAbs]
    exact_mod_cast discriminant
  have eq := parity_product
  rw [odd_product,primitive_even_product,←residue_magnitude,
    dedekindZeta_residue_def,realPlaces,complexPlaces,roots,absDisc,pow_zero,one_mul,
    ←mul_div_assoc,mul_pow] at eq
  have d : 0 < (den:ℝ) := by unfold den; positivity
  have r := NumberField.Units.regulator_pos E
  have dc : 0 < Real.sqrt ((7:ℝ)^350*71^414) := by positivity
  field_simp at eq
  rw [Nat.cast_ofNat] at eq
  rw [←eq]
  ring

#print axioms field_data
#print axioms primitive_even_product
#print axioms class_number_formula
end
end Proofs.Beal.Variable497Formula
