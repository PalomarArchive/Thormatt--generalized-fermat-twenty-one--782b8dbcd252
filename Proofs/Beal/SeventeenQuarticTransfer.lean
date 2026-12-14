module

public import Proofs.Beal.SeventeenFiveTorsion
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.Tactic

/-! # Transfer of fifth-torsion classes into the conductor-85 cyclotomic field -/

@[expose] public section
namespace Proofs.Beal.SeventeenQuarticTransfer

open NumberField SeventeenConductorSupport SeventeenFiveTorsion
open scoped nonZeroDivisors
noncomputable section

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.IsTorsionFree R S] [Module.Finite R S]

/-- Taking relative norms of an extended principal ideal annihilates its original class
by the extension degree. -/
theorem principal_power (x : ClassGroup R) (h : ClassGroup.extendedHom R S x = 1) :
    x ^ Module.finrank R S = 1 := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective x
  rw [ClassGroup.extendedHom_mk0, ClassGroup.mk0_eq_one_iff] at h
  obtain ⟨y, hy⟩ := h.principal
  change Ideal.map (algebraMap R S) I.val = Ideal.span {y} at hy
  have e := congrArg (Ideal.relNorm R) hy
  rw [Ideal.relNorm_algebraMap, Ideal.relNorm_singleton] at e
  rw [← map_pow]
  exact (ClassGroup.mk0_eq_one_iff _).mpr ⟨_, e⟩

/-- Prime-to-five extension of ideals is injective on fifth torsion. -/
theorem transfer_injective (cop : Nat.Coprime 5 (Module.finrank R S)) :
    Set.InjOn (ClassGroup.extendedHom R S) (fiveTorsion (ClassGroup R) : Set (ClassGroup R)) := by
  intro a ha b hb same
  have fifth : (a / b)^5 = 1 := by
    rw [div_pow, show a^5 = 1 from ha, show b^5 = 1 from hb, div_self']
  have d := principal_power (S := S) (a/b) (by rw [map_div, same, div_self'])
  apply div_eq_one.mp
  apply orderOf_eq_one_iff.mp
  apply Nat.dvd_one.mp
  rw [← cop]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one fifth) (orderOf_dvd_of_pow_eq_one d)

variable (K : IntermediateField ℚ E)

private theorem degree (quartic : Module.finrank ℚ K = 4) : Module.finrank (𝓞 K) O = 16 := by
  rw [← IsFractionRing.finrank_eq (𝓞 K) K O E]
  have t := Module.finrank_mul_finrank ℚ K E
  have e : Module.finrank ℚ E = 64 := (IsCyclotomicExtension.Rat.finrank 85 E).trans (by decide)
  rw [quartic, e] at t
  omega

/-- Any order-five class from a quartic subfield generates the entire fifth torsion
in the cyclotomic field once its ideals are extended. -/
theorem quartic_generator (quartic : Module.finrank ℚ K = 4)
    (x : ClassGroup (𝓞 K)) (order : orderOf x = 5) :
    Subgroup.zpowers (ClassGroup.extendedHom (𝓞 K) O x) = fiveTorsion (ClassGroup O) := by
  let f := ClassGroup.extendedHom (𝓞 K) O
  have hx : x ^ 5 = 1 := order ▸ pow_orderOf_eq_one x
  have hy : (f x)^5 = 1 := by rw [← map_pow, hx, map_one]
  have inj := transfer_injective (R := 𝓞 K) (S := O) (by rw [degree K quartic]; decide)
  have ne : f x ≠ 1 := by
    intro h
    have x1 : x = 1 := inj (show x ∈ fiveTorsion _ from hx) (one_mem _) (h.trans f.map_one.symm)
    rw [x1, orderOf_one] at order
    contradiction
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hy)
  rw [card_five_torsion, Nat.card_zpowers, orderOf_eq_prime hy ne]

open SeventeenStickelberger

def three : G := ⟨3, 57, by decide, by decide⟩
def quarticField := IntermediateField.fixedField (Subgroup.zpowers (sigma three))

theorem quartic_degree : Module.finrank ℚ quarticField = 4 := by
  have ord : orderOf three = 2^(3+1) :=
    orderOf_eq_prime_pow (by decide : ¬three ^ 2^3 = 1) (by decide : three ^ 2^(3+1) = 1)
  have deg : Module.finrank quarticField E = 16 := by
    rw [quarticField, IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, sigma,
      (IsCyclotomicExtension.Rat.galEquivZMod 85 E).symm.orderOf_eq three, ord]
    rfl
  have t := Module.finrank_mul_finrank ℚ quarticField E
  have e : Module.finrank ℚ E = 64 := (IsCyclotomicExtension.Rat.finrank 85 E).trans (by decide)
  rw [deg, e] at t
  omega

theorem j_fixes_field (x : quarticField) : j (x : E) = x := by
  apply (IntermediateField.mem_fixedField_iff _ _).mp x.property
  have eqn : (sigma three)^8 = j := by
    change (((IsCyclotomicExtension.Rat.galEquivZMod 85 E).symm three)^8) = _
    rw [← map_pow, show three^8 = exponent by decide]
    rfl
  rw [← eqn]
  exact Subgroup.npow_mem_zpowers _ _

theorem period_field_generator (x : ClassGroup (𝓞 quarticField)) (ord : orderOf x = 5) :
    Subgroup.zpowers (ClassGroup.extendedHom (𝓞 quarticField) O x) = fiveTorsion (ClassGroup O) :=
  quartic_generator quarticField quartic_degree x ord

end
end Proofs.Beal.SeventeenQuarticTransfer
