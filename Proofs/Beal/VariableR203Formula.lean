module

public import Proofs.Beal.VariableR203Even
public import Proofs.Beal.VariableR203Regulator
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.Tactic

/-! # Denominator-cleared residue identity at conductor 203

Only the odd product and the index of the orbit remain on the right.
Keep the even correction as a natural number on the left.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203Formula
open Finset NumberField VariableR203Parity Polynomial
open VariableR203Zeta (Character primitiveL E residue_magnitude)
open VariableR203OrbitUnits (orbitUnits)
open VariableR203Correction (correctedLog)
open VariableR203Even (evenFactor)
open VariableR203Regulator (even_product)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

/-- The field constants in the analytic class number formula. -/
theorem field_data : InfinitePlace.nrRealPlaces E = 0 ∧ InfinitePlace.nrComplexPlaces E = 84 ∧
    NumberField.Units.torsionOrder E = 406 ∧ (discr E).natAbs = 7^140 * 29^162 := by
  refine ⟨IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero E (by decide : 2 < 203),
    (IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 203 E).trans (by decide),
    (IsCyclotomicExtension.Rat.torsionOrder_eq (n := 203) (K := E)).trans (by decide), ?_⟩
  exact (IsCyclotomicExtension.Rat.natAbs_discr 203 E).trans (by decide +kernel)

theorem class_number_formula :
    (evenFactor:ℝ) * 2^84 * (classNumber E:ℝ) =
      406 * 84 * (∏ χ ∈ oddChars, ‖primitiveBernoulli χ‖) * (orbitUnits.index:ℝ) := by
  obtain ⟨realPlaces,complexPlaces,roots,discriminant⟩ := field_data
  have absDisc : |(discr E : ℝ)| = (7:ℝ)^140 * 29^162 := by
    rw [←Int.cast_abs,←Int.natCast_natAbs]
    exact_mod_cast discriminant
  have eq := congrArg (fun z : ℝ => z * evenFactor) parity_product
  have even : (∏ χ ∈ evenChars, ‖primitiveLog χ‖) * (evenFactor:ℝ) =
      84 * NumberField.Units.regulator E * orbitUnits.index := by
    rw [mul_comm,←VariableR203Even.full_product,even_product]
  rw [mul_assoc _ (∏ χ ∈ evenChars, ‖primitiveLog χ‖),even,←residue_magnitude,
    dedekindZeta_residue_def,realPlaces,complexPlaces,roots,absDisc,pow_zero,one_mul,
    ←mul_div_assoc,mul_pow] at eq
  have r := NumberField.Units.regulator_pos E
  have dc : 0 < Real.sqrt ((7:ℝ)^140*29^162) := by positivity
  field_simp at eq
  rw [Nat.cast_ofNat] at eq
  linarith only [eq]

#print axioms field_data
#print axioms class_number_formula
end
end Proofs.Beal.VariableR203Formula
