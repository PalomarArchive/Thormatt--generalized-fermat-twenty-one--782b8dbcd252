module

public import Proofs.Beal.Variable755Even
public import Proofs.Beal.Variable755Bernoulli
public import Proofs.Beal.Variable755Zeta
public import Proofs.Beal.Variable755Regulator
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Tactic

/-! # The class number of the degree-24 fixed field at conductor 755

The discriminant in the tower and the possible roots of unity suffice.
We compare the square of the residue formula with the two bounds before
cancelling the known powers of five.
-/

@[expose] public section
namespace Proofs.Beal.Variable755ClassNumber

open Finset NumberField Variable755Field Variable755Parity
open Variable755Units (real_places complex_places orbitUnits index_prime_to_five)
open Variable755Correction (correctedLog)
open Variable755Bernoulli (odd_product)
open scoped Classical Variable755Field
noncomputable section
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2000000

theorem torsion_bound : NumberField.Units.torsionOrder K ∣ 1510 := by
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
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n:=755) (K:=E)] at hd
  exact hd

theorem discr_bound : (discr K).natAbs ∣ 5^18 * 151^24 := by
  have div : (discr K).natAbs ^ 25 ∣ (discr E).natAbs := by
    rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) E (𝓞 E), degq]
    exact dvd_mul_left _ _
  have big : (discr E).natAbs = 5^450 * 151^596 :=
    (IsCyclotomicExtension.Rat.natAbs_discr 755 E).trans (by decide +kernel)
  rw [big] at div
  apply (Nat.pow_dvd_pow_iff (by decide : 25 ≠ 0)).mp
  exact div.trans (by decide +kernel)

private theorem cancel_test (h D w I : ℕ) (hd : D ∣ 5^18 * 151^24)
    (hw : w ∣ 1510) (hi : ¬5 ∣ I)
    (eq : 26^2*(5^18*151^20)*h^2 = 17955^2*w^2*D*I^2) : ¬125 ∣ h := by
  have test : 26^2*h^2 ∣ 625*(3591^2*302^2*151^4)*I^2 := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5^18*151^20)
    rw [←mul_assoc _ (26^2),mul_comm _ (26^2), eq, ← mul_assoc _ _ (I^2)]
    apply Nat.mul_dvd_mul_right
    rw [show 5^18*151^20*(625*(3591^2*302^2*151^4)) =
      17955^2*1510^2*(5^18*151^24) by decide +kernel]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hw _)) hd
  intro bad
  have dv : 625*5 ∣ 625*((3591^2*302^2*151^4)*I^2) := by
    rw [←mul_assoc]
    exact dvd_trans (by decide : 625*5 ∣ 125^2)
      ((dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd bad 2) _).trans test)
  have h5 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 625) dv
  exact hi ((by decide : Nat.Prime 5).dvd_of_dvd_pow
    (((by decide : Nat.Prime 5).dvd_mul.mp h5).resolve_left (by decide)))

theorem primitive_even_product :
    (∏ χ ∈ evenChars, ‖primitiveLog χ‖) =
      NumberField.Units.regulator K * (orbitUnits.index : ℝ) / 39 := by
  have eq := Variable755Regulator.even_product
  rw [Variable755Even.full_product] at eq
  linarith only [eq]

/-- The squared class number identity, with the actual field discriminant
and actual torsion order retained on the right. -/
theorem class_number_formula :
    26^2 * (5^18 * 151^20) * classNumber K ^ 2 =
      17955^2 * NumberField.Units.torsionOrder K ^ 2 * (discr K).natAbs * orbitUnits.index ^ 2 := by
  have eq := parity_product
  rw [odd_product, primitive_even_product, ← Variable755Zeta.residue_magnitude,
    dedekindZeta_residue_def, real_places, complex_places, pow_zero, one_mul,
    ← Int.cast_abs, ← Int.natCast_natAbs, ← mul_div_assoc, mul_pow] at eq
  have dpos : 0 < (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have wpos := NumberField.Units.torsionOrder_pos K
  have rpos := NumberField.Units.regulator_pos K
  have clear := (div_eq_iff (by positivity)).mp eq
  have num :
      26 * Real.sqrt ((5:ℝ)^18 * 151^20) * classNumber K =
        17955 * NumberField.Units.torsionOrder K * Real.sqrt (discr K).natAbs * orbitUnits.index := by
    apply mul_left_cancel₀ (show Real.pi^12 * NumberField.Units.regulator K ≠ 0 by positivity)
    linear_combination (13 / 2048) * clear
  have h2 := congrArg (fun x : ℝ => x^2) num
  simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (5:ℝ)^18 * 151^20),
    Real.sq_sqrt (Nat.cast_nonneg (discr K).natAbs)] at h2
  exact_mod_cast h2

theorem class_number_bound : ¬ 125 ∣ classNumber K :=
  cancel_test _ _ _ _ discr_bound torsion_bound index_prime_to_five class_number_formula

#print axioms discr_bound
#print axioms torsion_bound
#print axioms primitive_even_product
#print axioms class_number_formula
#print axioms class_number_bound

end
end Proofs.Beal.Variable755ClassNumber
