module

public import Proofs.Beal.Variable611Even
public import Proofs.Beal.Variable611Bernoulli
public import Proofs.Beal.Variable611Regulator
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.Tactic

/-! # The class number of ℚ(ζ₆₁₁) is prime to thirteen

Dividing the even character correction by the orbit cofactor gives
1774240608 / 276 = 6428408. The normalized odd product
divided by this number has reduced denominator 114793.
-/

@[expose] public section
namespace Proofs.Beal.Variable611ClassNumber

open Finset NumberField Variable611Parity
open Variable611Zeta (Character primitiveL E residue_magnitude)
open Variable611OrbitUnits (orbitUnits index_prime_to_thirteen)
open Variable611Correction (correctedLog)
open Variable611Bernoulli (oddFactor odd_product)
open Variable611Regulator (even_product)
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

def multiplier : ℕ := 6013964961765480821903412834343540666823034559306146438521717617581124153186747383800349637138593346292705206258468828267366429615258015168398686225

/-- The field constants in the analytic class number formula. -/
theorem field_data : InfinitePlace.nrRealPlaces E = 0 ∧ InfinitePlace.nrComplexPlaces E = 276 ∧
    NumberField.Units.torsionOrder E = 1222 ∧ (discr E).natAbs = 13^506 * 47^540 := by
  refine ⟨IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero E (by decide : 2 < 611),
    (IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 611 E).trans (by decide),
    (IsCyclotomicExtension.Rat.torsionOrder_eq (n := 611) (K := E)).trans (by decide), ?_⟩
  exact (IsCyclotomicExtension.Rat.natAbs_discr 611 E).trans (by decide +kernel)

theorem primitive_even_product :
    (∏ χ ∈ evenChars, ‖primitiveLog χ‖) =
      NumberField.Units.regulator E * (orbitUnits.index : ℝ) / 6428408 := by
  have eq : (∏ χ ∈ evenChars, ‖correctedLog χ‖) =
      276 * NumberField.Units.regulator E * (orbitUnits.index : ℝ) := even_product
  rw [Variable611Even.full_product] at eq
  linarith only [eq]

private def expectedProduct : ℝ :=
  (2 * Real.pi)^276 * NumberField.Units.regulator E * (multiplier * orbitUnits.index : ℕ) /
    (1222 * Real.sqrt (13^506 * 47^540))

/-- A denominator-cleared formula for the class number. -/
theorem class_number_formula : 114793 * classNumber E = multiplier * orbitUnits.index := by
  have values : 114793 * (∏ χ ∈ univ.erase (1 : Character), ‖primitiveL χ 1‖) = expectedProduct := by
    have eq := parity_product
    rw [odd_product, primitive_even_product,
      show oddFactor = 336782037858866926026591118723238277342089935321144200557216186584542952578457853492819579679761227392391491550474254382972520058454448849430326428600 by decide] at eq
    unfold expectedProduct multiplier
    push_cast at eq ⊢
    apply (eq_div_iff (show (1222:ℝ) * Real.sqrt (13^506 * 47^540) ≠ 0 by positivity)).mpr
    rw [mul_pow]
    linear_combination (114793 * 1222) * eq
  obtain ⟨realPlaces, complexPlaces, roots, discriminant⟩ := field_data
  have absDisc : |(discr E : ℝ)| = (13:ℝ)^506 * 47^540 := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast discriminant
  have residue := (congrArg (fun t : ℝ => 114793 * t) residue_magnitude).trans values
  rw [dedekindZeta_residue_def, realPlaces, complexPlaces, roots, absDisc, expectedProduct] at residue
  simp only [pow_zero, one_mul] at residue
  have pos := NumberField.Units.regulator_pos E
  have eq : (114793:ℝ) * (classNumber E : ℝ) = ((multiplier * orbitUnits.index : ℕ):ℝ) := by
    apply mul_left_cancel₀ (show (2 * Real.pi)^276 * NumberField.Units.regulator E ≠ 0 by positivity)
    rw [← mul_div_assoc] at residue
    rw [← mul_assoc, mul_comm _ (114793:ℝ), mul_assoc (114793:ℝ)]
    exact (div_left_inj₀ (show (1222:ℝ) * Real.sqrt (13^506 * 47^540) ≠ 0 by positivity)).mp residue
  exact_mod_cast eq

/-- The full class number has trivial thirteen-part. -/
theorem class_number_thirteens : ¬ 13 ∣ classNumber (CyclotomicField 611 ℚ) := by
  intro h
  have div : 13 ∣ 114793 * classNumber E := dvd_mul_of_dvd_right h 114793
  rw [class_number_formula] at div
  exact index_prime_to_thirteen
    (((by decide : Nat.Prime 13).dvd_mul.mp div).resolve_left (by decide))

#print axioms field_data
#print axioms primitive_even_product
#print axioms class_number_formula
#print axioms class_number_thirteens

end
end Proofs.Beal.Variable611ClassNumber
