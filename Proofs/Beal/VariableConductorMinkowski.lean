module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # Bounding the exponent via small prime ideals

It suffices to check sixth powers of ideals. Principal sixth powers
exclude eleven-torsion even in a nontrivial class group.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorMinkowski
open NumberField NumberField.InfinitePlace Module Ideal
open scoped Real nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1000000

variable {F : Type*} [Field F] [NumberField F]

def bound (F : Type*) [Field F] [NumberField F] : ℝ :=
  (4 / π) ^ nrComplexPlaces F * ((Nat.factorial (finrank ℚ F) : ℝ) /
    (finrank ℚ F : ℝ) ^ (finrank ℚ F) * Real.sqrt |(discr F:ℝ)|)

def Good (I : Ideal (𝓞 F)) : Prop := Submodule.IsPrincipal (I^6)

theorem good_iff (I : (Ideal (𝓞 F))⁰) :
    Good (I:Ideal (𝓞 F)) ↔ ClassGroup.mk0 I ^ 6 = 1 := by
  rw [←map_pow,ClassGroup.mk0_eq_one_iff]
  rfl

theorem good_of_factors {I : Ideal (𝓞 F)} (hi : I ≠ 0)
    (good : ∀ P : Ideal (𝓞 F), P.IsMaximal → P ∣ I → Good P) : Good I := by
  let S := (Ideal.isPrincipalSubmonoid (𝓞 F)).comap (powMonoidHom 6)
  change I ∈ S
  rw [← Ideal.prod_normalizedFactors_eq_self hi]
  refine S.multiset_prod_mem _ (fun P hP => ?_)
  have hd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
  have pn : P ≠ 0 := by rintro rfl; exact hi (zero_dvd_iff.mp hd)
  have hp := ((mem_normalizedFactors_iff hi).mp hP).1
  exact good P (hp.isMaximal pn) hd

theorem class_power {B : ℕ} (hb : bound F ≤ B)
    (good : ∀ P : Ideal (𝓞 F), P.IsMaximal → absNorm P ≤ B → Good P)
    (x : ClassGroup (𝓞 F)) : x^6=1 := by
  obtain ⟨I,rfl,hn⟩ := exists_ideal_in_class_of_norm_le x
  apply (good_iff I).mp
  apply good_of_factors (nonZeroDivisors.coe_ne_zero I)
  intro P hp hd
  have hle := Nat.le_of_dvd (absNorm_pos_of_nonZeroDivisors I)
    (absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hd))
  exact good P hp (hle.trans (Nat.cast_le.mp (hn.trans hb)))

theorem class_number {B : ℕ} (hb : bound F ≤ B)
    (good : ∀ P : Ideal (𝓞 F), P.IsMaximal → absNorm P ≤ B → Good P) :
    Nat.Coprime 11 (classNumber F) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  apply (by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr
  intro h
  have hc : 11 ∣ Nat.card (ClassGroup (𝓞 F)) := by rw [Nat.card_eq_fintype_card]; exact h
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 11 hc
  have := orderOf_dvd_of_pow_eq_one (class_power hb good x)
  rw [hx] at this
  exact (by decide : ¬11 ∣ 6) this

theorem real_bound [IsTotallyReal F] (deg : finrank ℚ F=10)
    (disc : (discr F).natAbs ∣ 11^9*23^5) : bound F ≤ (46000:ℕ) := by
  have h := Nat.le_of_dvd (by decide : 0 < 11^9*23^5) disc
  have hs : |(discr F:ℝ)| ≤ (123193183:ℝ)^2 := by
    rw [←Int.cast_abs,←Int.natCast_natAbs]
    exact_mod_cast (h.trans (by decide : 11^9*23^5 ≤ 123193183^2))
  have hh := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 123193183)] at hh
  rw [bound,deg,nrComplexPlaces_eq_zero_iff.mpr inferInstance,pow_zero,one_mul]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (by norm_num [Nat.factorial])

theorem imaginary_bound (deg : finrank ℚ F=10)
    (disc : (discr F).natAbs ∣ 11^8*23^5) : bound F ≤ (46000:ℕ) := by
  have h := Nat.le_of_dvd (by decide : 0 < 11^8*23^5) disc
  have hs : |(discr F:ℝ)| ≤ (37144142:ℝ)^2 := by
    rw [←Int.cast_abs,←Int.natCast_natAbs]
    exact_mod_cast (h.trans (by decide : 11^8*23^5 ≤ 37144142^2))
  have hh := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 37144142)] at hh
  have nc : nrComplexPlaces F ≤ 5 := by
    have := card_add_two_mul_card_eq_rank F
    omega
  have hd : (4/π)^nrComplexPlaces F ≤ (4/(3.14:ℝ))^5 := by
    apply (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 4/π)
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_d2.le) _).trans
    exact pow_le_pow_right₀ (by norm_num) nc
  rw [bound,deg]
  refine (mul_le_mul hd (mul_le_mul_of_nonneg_left hh (by positivity))
    (by positivity) (by positivity)).trans ?_
  norm_num [Nat.factorial]

#print axioms good_of_factors
#print axioms class_number
#print axioms real_bound
#print axioms imaginary_bound
end
end Proofs.Beal.VariableConductorMinkowski
