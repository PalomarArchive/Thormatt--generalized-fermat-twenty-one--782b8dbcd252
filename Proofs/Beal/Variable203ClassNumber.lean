module

public import Proofs.Beal.Variable203Even
public import Proofs.Beal.Variable203Bernoulli
public import Proofs.Beal.Variable203Zeta
public import Proofs.Beal.Variable203Regulator
public import Proofs.Beal.Variable203Real
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Tactic

/-! # The class number of the degree-24 fixed field at conductor 203

The discriminant in the tower and the possible roots of unity suffice.
We compare the square of the residue formula with the two bounds before
cancelling the full power of seven.
-/

@[expose] public section
namespace Proofs.Beal.Variable203ClassNumber

open Finset NumberField Variable203Field Variable203Parity
open Variable203Units (real_places complex_places orbitUnits index_prime_to_seven)
open Variable203Correction (correctedLog)
open Variable203Bernoulli (odd_product)
open scoped Classical Variable203Field
noncomputable section
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2000000

theorem torsion_bound : NumberField.Units.torsionOrder K ∣ 406 := by
  obtain ⟨μ,hμ⟩ : ∃ μ : NumberField.Units.torsion K,
      orderOf μ = NumberField.Units.torsionOrder K :=
    IsCyclic.exists_ofOrder_eq_natCard
  rw [← IsPrimitiveRoot.iff_orderOf, ← IsPrimitiveRoot.coe_submonoidClass_iff,
    ← IsPrimitiveRoot.coe_units_iff] at hμ
  have hk := hμ.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have he := hk.map_of_injective (algebraMap K E).injective
  have : NeZero (NumberField.Units.torsionOrder K) :=
    ⟨NumberField.Units.torsionOrder_ne_zero K⟩
  have hd := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot he
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n:=203) (K:=E)] at hd
  exact hd

theorem discr_bound : (discr K).natAbs ∣ 7^20 * 29^24 := by
  have div : (discr K).natAbs ^ 7 ∣ (discr E).natAbs := by
    rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) E (𝓞 E), degq]
    exact dvd_mul_left _ _
  have big : (discr E).natAbs = 7^140 * 29^162 :=
    (IsCyclotomicExtension.Rat.natAbs_discr 203 E).trans (by decide +kernel)
  rw [big] at div
  apply (Nat.pow_dvd_pow_iff (by decide : 7 ≠ 0)).mp
  exact div.trans (by decide +kernel)

private theorem cancel_test (h D w I : ℕ) (hd : D ∣ 7^20*29^24)
    (hw : w ∣ 406) (hi : ¬7 ∣ I)
    (eq : 14^2*(7^20*29^18)*h^2 = 9*w^2*D*I^2) : ¬7 ∣ h := by
  have test : h^2 ∣ 9*29^8*I^2 := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 14^2*(7^20*29^18))
    rw [eq, ← mul_assoc _ _ (I^2)]
    apply Nat.mul_dvd_mul_right
    rw [show 14^2*(7^20*29^18)*(9*29^8) = 9*406^2*(7^20*29^24) by decide +kernel]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 9 (pow_dvd_pow_of_dvd hw _)) hd
  intro bad
  have dv := dvd_trans (dvd_pow bad (by decide : 2 ≠ 0)) test
  exact hi ((by decide : Nat.Prime 7).dvd_of_dvd_pow
    (((by decide : Nat.Prime 7).dvd_mul.mp dv).resolve_left (by decide)))

theorem primitive_even_product :
    (∏ χ ∈ evenChars, ‖primitiveLog χ‖) =
      NumberField.Units.regulator K * (orbitUnits.index : ℝ) / 48 := by
  have eq := Variable203Regulator.even_product
  rw [Variable203Even.full_product] at eq
  linarith only [eq]

/-- The squared class number identity, with the actual field discriminant
and actual torsion order retained on the right. -/
theorem class_number_formula :
    14^2 * (7^20 * 29^18) * classNumber K ^ 2 =
      9 * NumberField.Units.torsionOrder K ^ 2 * (discr K).natAbs * orbitUnits.index ^ 2 := by
  have eq := parity_product
  rw [odd_product, primitive_even_product, ← Variable203Zeta.residue_magnitude,
    dedekindZeta_residue_def, real_places, complex_places, pow_zero, one_mul,
    ← Int.cast_abs, ← Int.natCast_natAbs, ← mul_div_assoc, mul_pow] at eq
  have dpos : 0 < (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have wpos := NumberField.Units.torsionOrder_pos K
  have rpos := NumberField.Units.regulator_pos K
  have clear := (div_eq_iff (by positivity)).mp eq
  have num :
      14 * Real.sqrt ((7:ℝ)^20 * 29^18) * classNumber K =
        3 * NumberField.Units.torsionOrder K * Real.sqrt (discr K).natAbs * orbitUnits.index := by
    apply mul_left_cancel₀ (show Real.pi^12 * NumberField.Units.regulator K ≠ 0 by positivity)
    linear_combination (7 / 2048) * clear
  have h2 := congrArg (fun x : ℝ => x^2) num
  simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (7:ℝ)^20 * 29^18),
    Real.sq_sqrt (Nat.cast_nonneg (discr K).natAbs), show (3:ℝ)^2 = 9 by norm_num] at h2
  exact_mod_cast h2

theorem class_number_sevens : ¬ 7 ∣ classNumber K :=
  cancel_test _ _ _ _ discr_bound torsion_bound index_prime_to_seven class_number_formula

theorem classes : Nat.Coprime 7 (classNumber K) :=
  (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr class_number_sevens

theorem no_inverted : VariableDetection.NoInvertedClasses 7 J :=
  Variable203Units.no_inverted classes

theorem norm_classes : VariableRealFactor.NormClasses 7 (CyclotomicField 29 ℚ) :=
  Variable203Real.norm_classes classes

#print axioms discr_bound
#print axioms torsion_bound
#print axioms primitive_even_product
#print axioms class_number_formula
#print axioms class_number_sevens
#print axioms no_inverted
#print axioms norm_classes

end
end Proofs.Beal.Variable203ClassNumber
