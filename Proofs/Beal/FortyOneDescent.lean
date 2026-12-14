module

public import Proofs.Beal.FortyOneRealFactor
public import Proofs.Beal.FortyOneQuotient
import all Proofs.Beal.FortyOneQuotient
import Proofs.Beal.FortyOneFrobenius
import Mathlib.Tactic

/-! # The three real curve branches for the signature (41, 41, 7)

Under the two class hypotheses and real unit detection, a primitive signed
solution supplies a nonzero integral root and a point over the real field.
The divisibilities in each branch specify which residue disk to use.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneDescent

open NumberField FortyOneRealFactor
open FortyOneBranches (ratioSquared)
noncomputable section

/-- The branch approaching one of the two points above X = 2 − t. -/
def Axis (a b u : ℤ) (y : O) : Prop :=
  ¬ (41 : ℤ) ∣ a + b ∧ (49 : ℤ) ∣ a * b ∧ ¬ (7 : ℤ) ∣ u ∧
  a + b = u ^ 7 ∧ quadratic a b = y ^ 7 ∧
  ((2 - realTrace) ^ 4 * ((a : K) - b) / (2 * (u : K) ^ 7)) ^ 2 =
    ((2 - realTrace) * (y : K) / (u : K) ^ 2) ^ 7 +
      ((2 - realTrace) ^ 4 / 2) ^ 2 * ratioSquared realTrace

/-- The unramified diagonal approaches infinity on the curve scaled by 41³/2. -/
def Unramified (a b u : ℤ) (y : O) : Prop :=
  ¬ (41 : ℤ) ∣ a + b ∧ (49 : ℤ) ∣ a + b ∧ (7 : ℤ) ∣ u ∧ ¬ (7 : ℤ) ∣ a * b ∧
  a + b = u ^ 7 ∧ 41 ^ 6 * quadratic a b = delta * y ^ 7 ∧
  (41 ^ 3 * ((a : K) - b) / (2 * (u : K) ^ 7)) ^ 2 =
    ((y : K) / (u : K) ^ 2) ^ 7 + (41 ^ 3 / 2 : K) ^ 2 * ratioSquared realTrace

/-- The ramified diagonal carries the extra factor 41⁶ in the rational sum. -/
def Ramified (a b u : ℤ) (y : O) : Prop :=
  (41 : ℤ) ∣ a + b ∧ (49 : ℤ) ∣ a + b ∧ (7 : ℤ) ∣ u ∧ ¬ (7 : ℤ) ∣ a * b ∧
  a + b = 41 ^ 6 * u ^ 7 ∧ quadratic a b = delta * y ^ 7 ∧
  (64 * ((a : K) - b) / (u : K) ^ 7) ^ 2 =
    (4 * (y : K) / (u : K) ^ 2) ^ 7 + (64 * 41 ^ 6 : K) ^ 2 * ratioSquared realTrace

private theorem map_delta : algebraMap O K delta = 2 - realTrace := by
  rw [delta, map_sub, map_ofNat]
  rfl

theorem real_delta_ne_zero : 2 - realTrace ≠ 0 := by
  rw [← map_delta]
  exact fun h => delta_ne_zero (Subtype.ext h)

private theorem map_quadratic (a b : ℤ) :
    algebraMap O K (quadratic a b) = FortyOneBranches.quadratic realTrace a b :=
  quadratic_field a b

/-- The quadratic factor is a product of nonzero linear factors in the ambient field. -/
theorem quadratic_ne_zero {a b c : ℤ} (he : a ^ 41 + b ^ 41 = c ^ 7) (hc : c ≠ 0) :
    quadratic a b ≠ 0 := by
  have h₁ := FortyOneQuotient.linear_ne primitive he hc
  have h₂ := FortyOneQuotient.linear_ne primitive.inv he hc
  have prod : algebraMap K C41 (FortyOneBranches.quadratic realTrace a b) =
      ((a : C41) + b * zeta) * ((a : C41) + b * zeta⁻¹) := by
    have hz := primitive.ne_zero (by decide)
    unfold FortyOneBranches.quadratic
    rw [map_add, map_add, map_pow, map_mul, map_mul, map_pow,
      map_intCast, map_intCast, show algebraMap K C41 realTrace = zeta + zeta⁻¹ from rfl]
    field_simp
    ring
  intro h
  rw [← map_quadratic, h, map_zero, map_zero] at prod
  exact mul_ne_zero h₁ h₂ prod.symm

/-- The quotient descent, rational slope test and extraction of a real seventh
root produce all the integer and field data of one of the three branches. -/
theorem descent (minus : FortyOneQuotient.NoInvertedSevenClasses C41)
    (classes : Nat.Coprime 7 (classNumber K)) (detect : UnitDetection)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a ^ 41 + b ^ 41 = c ^ 7) (hn : a * b * c ≠ 0) :
    IsCoprime a b ∧ ∃ (u : ℤ) (y : O), u ≠ 0 ∧ y ≠ 0 ∧
      (Axis a b u y ∨ Unramified a b u y ∨ Ramified a b u y) := by
  obtain ⟨hab, e, u, _, cases, hs, ram, _, _, hu, _⟩ := FortyOneBranches.integer_factors hg he hn
  have huK : (u : K) ≠ 0 := by exact_mod_cast hu
  have hc := right_ne_zero_of_mul hn
  have hq := quadratic_ne_zero he hc
  have quotient := FortyOneQuotient.quotient_seventh primitive minus hg he hc
  have cross := FortyOneFrobenius.crossDifference_zero primitive hab quotient
  refine ⟨hab, u, ?_⟩
  rcases FortyOneSlope.integer_branches hab cases he hs cross with
    ⟨rfl, ha, h7⟩ | ⟨hd, h7, hp⟩
  · have h41 : ¬ (41 : ℤ) ∣ a + b := fun h => Nat.zero_ne_one (ram.mpr h)
    simp only [mul_zero, pow_zero, one_mul] at hs
    obtain ⟨y, hy⟩ := axis_root classes detect hg he hn h41 ha
    have hK := congrArg (algebraMap O K) hy
    rw [map_quadratic, map_pow] at hK
    refine ⟨y, hu, fun hz => hq (by rw [hy, hz]; simp), .inl ⟨h41, ha, h7, hs, hy, ?_⟩⟩
    exact FortyOneBranches.axis_point real_delta_ne_zero huK (by exact_mod_cast hs) hK
  · rcases cases with rfl | rfl
    · have h41 : ¬ (41 : ℤ) ∣ a + b := fun h => Nat.zero_ne_one (ram.mpr h)
      simp only [mul_zero, pow_zero, one_mul] at hs
      obtain ⟨y, hy⟩ := unramified_root classes detect hg he hn h41 hd hp
      have hK := congrArg (algebraMap O K) hy
      rw [map_mul, map_pow, map_ofNat, map_quadratic, map_mul, map_delta, map_pow] at hK
      have hne := mul_ne_zero (pow_ne_zero 6 (by norm_num : (41 : O) ≠ 0)) hq
      refine ⟨y, hu, fun hz => hne (by rw [hy, hz]; simp),
        .inr (.inl ⟨h41, hd, h7, hp, hs, hy, ?_⟩)⟩
      exact FortyOneBranches.unramified_point real_delta_ne_zero huK (by exact_mod_cast hs) hK
    · have h41 := ram.mp rfl
      rw [mul_one] at hs
      obtain ⟨y, hy⟩ := ramified_root classes detect hg he hn h41 hd hp
      have hK := congrArg (algebraMap O K) hy
      rw [map_quadratic, map_mul, map_delta, map_pow] at hK
      refine ⟨y, hu, fun hz => hq (by rw [hy, hz]; simp),
        .inr (.inr ⟨h41, hd, h7, hp, hs, hy, ?_⟩)⟩
      exact FortyOneBranches.ramified_point real_delta_ne_zero huK (by exact_mod_cast hs) hK

#print axioms real_delta_ne_zero
#print axioms quadratic_ne_zero
#print axioms descent

end
end Proofs.Beal.FortyOneDescent
