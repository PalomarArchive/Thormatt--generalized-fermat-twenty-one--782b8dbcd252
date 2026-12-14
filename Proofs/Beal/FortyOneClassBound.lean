module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.Tactic

/-! # The seven-torsion in the conductor-287 ideal class group

The automorphism inverting the 41st roots and fixing the seventh roots is
a fourth power. If the class number has at most one factor of seven, this
involution fixes the entire subgroup killed by seven.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneClassBound

open NumberField FractionalIdeal
open scoped nonZeroDivisors
noncomputable section

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem seventh_is_power {C : Type*} [CommGroup C] [Finite C]
    (small : ¬49 ∣ Nat.card C) {x y : C} (ox : orderOf x = 7) (hy : y^7 = 1) :
    ∃ n : ℕ, x^n = y := by
  let H := Subgroup.zpowers x
  have hc : Nat.card H = 7 := (Nat.card_zpowers x).trans ox
  have hi : ¬7 ∣ H.index := by
    rintro ⟨k, hk⟩
    apply small
    refine ⟨k, ?_⟩
    rw [← H.card_mul_index, hc, hk]
    ring
  let f := QuotientGroup.mk' H
  have hq : f y = 1 := by
    by_contra ne
    have oq : orderOf (f y) = 7 := orderOf_eq_prime (by rw [← map_pow, hy, map_one]) ne
    apply hi
    rw [Subgroup.index_eq_card, ← oq]
    exact orderOf_dvd_natCard _
  exact mem_powers_iff_mem_zpowers.mpr ((QuotientGroup.eq_one_iff (N := H) y).mp hq)

abbrev G := (ZMod 287)ˣ
def exponent : G := ⟨204, 204, by decide, by decide⟩
private def liftExponent : G := ⟨85, 260, by decide, by decide⟩

variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {287} ℚ E]

def sigma (a : G) : E ≃ₐ[ℚ] E := (IsCyclotomicExtension.Rat.galEquivZMod 287 E).symm a

/-- The exponent is −1 modulo 41 and 1 modulo 7. -/
abbrev j := sigma E exponent

theorem j_zeta {w : E} (hw : w^287 = 1) : j E w = w^204 := by
  rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq 287 E (j E) hw]
  simp [j, sigma, exponent, ZMod.val_ofNat]

theorem j_z {z : E} (hz : z^41 = 1) : j E z = z⁻¹ := by
  have h : z^287 = 1 := by rw [show 287 = 41*7 by decide, pow_mul, hz, one_pow]
  rw [j_zeta E h]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, show 204+1 = 41*5 by decide, pow_mul, hz, one_pow]

theorem j_xi {ξ : E} (hξ : ξ^7 = 1) : j E ξ = ξ := by
  have h : ξ^287 = 1 := by rw [show 287 = 7*41 by decide, pow_mul, hξ, one_pow]
  rw [j_zeta E h, show 204 = 7*29+1 by decide, pow_succ, pow_mul, hξ, one_pow, one_mul]

abbrev FI := FractionalIdeal (𝓞 E)⁰ E
abbrev sigmaO (a : G) := RingOfIntegers.mapRingEquiv (sigma E a).toRingEquiv
abbrev jO := sigmaO E exponent

def onUnitIdeal (a : G) : (FI E)ˣ ≃* (FI E)ˣ :=
  Units.mapEquiv (ringEquivOfRingEquiv E E (sigmaO E a)).toMulEquiv

private theorem comp_ideal (a b : G) (I : (FI E)ˣ) :
    onUnitIdeal E (a*b) I = onUnitIdeal E a (onUnitIdeal E b I) := by
  have comp : sigmaO E (a*b) = (sigmaO E b).trans (sigmaO E a) := by
    apply RingEquiv.ext
    intro v
    apply RingOfIntegers.coe_injective
    change sigma E (a*b) _ = sigma E a (sigma E b _)
    rw [sigma, map_mul]
    rfl
  apply Units.ext
  change ringEquivOfRingEquiv E E (sigmaO E (a*b)) _ = _
  rw [comp, ringEquivOfRingEquiv_trans_apply E E E]
  rfl

private theorem one_ideal (I : (FI E)ˣ) : onUnitIdeal E 1 I = I := by
  have one : sigmaO E 1 = RingEquiv.refl (𝓞 E) := by
    apply RingEquiv.ext
    intro v
    apply RingOfIntegers.coe_injective
    change sigma E 1 _ = _
    rw [sigma, map_one]
    rfl
  apply Units.ext
  change ringEquivOfRingEquiv E E (sigmaO E 1) _ = _
  rw [one, ringEquivOfRingEquiv_refl]
  rfl

private theorem map_trivial (a : G) {I : (FI E)ˣ} (hi : ClassGroup.mk E I = 1) :
    ClassGroup.mk E (onUnitIdeal E a I) = 1 := by
  rw [ClassGroup.mk_eq_one_iff, FractionalIdeal.isPrincipal_iff] at hi ⊢
  obtain ⟨x, hx⟩ := hi
  use IsFractionRing.ringEquivOfRingEquiv (K:=E) (L:=E) (sigmaO E a) x
  change ringEquivOfRingEquiv E E (sigmaO E a) (I:FI E) = _
  rw [hx, ringEquivOfRingEquiv_spanSingleton]

private theorem map_class_eq (g : G) {I J : (FI E)ˣ}
    (same : ClassGroup.mk E I = ClassGroup.mk E J) :
    ClassGroup.mk E (onUnitIdeal E g I) = ClassGroup.mk E (onUnitIdeal E g J) := by
  have principal : ClassGroup.mk E (I / J) = 1 := by rw [map_div, same, div_self']
  have mapped := map_trivial E g principal
  rwa [map_div, map_div, div_eq_one] at mapped

/-- The lift of the involution acts on the cyclic subgroup by a scalar
whose eighth power is one in the field of seven elements. Its fourth
power must already be one. -/
theorem fixed_of_not_dvd (small : ¬49 ∣ classNumber E) (I : (FI E)ˣ)
    (killed : (ClassGroup.mk E I)^7 = 1) :
    ClassGroup.mk E (onUnitIdeal E exponent I) = ClassGroup.mk E I := by
  by_cases trivial : ClassGroup.mk E I = 1
  · exact (map_trivial E exponent trivial).trans trivial.symm
  let x := ClassGroup.mk E I
  have ox : orderOf x = 7 := orderOf_eq_prime killed trivial
  have smallCard : ¬49 ∣ Nat.card (ClassGroup (𝓞 E)) := by
    simpa only [Nat.card_eq_fintype_card, classNumber] using small
  have mapped : ClassGroup.mk E (onUnitIdeal E liftExponent I)^7 = 1 := by
    rw [← map_pow, ← map_pow]
    exact map_trivial E liftExponent (I := I^7) (by rw [map_pow, killed])
  obtain ⟨n, step⟩ := seventh_is_power smallCard ox mapped
  have iter (k : ℕ) : ClassGroup.mk E (onUnitIdeal E (liftExponent^k) I) = x^(n^k) := by
    induction k with
    | zero => simp only [pow_zero, one_ideal, pow_one, x]
    | succ k ih =>
      rw [pow_succ' liftExponent k, comp_ideal]
      have same : ClassGroup.mk E (onUnitIdeal E (liftExponent^k) I) =
          ClassGroup.mk E (I^(n^k)) := by rwa [map_pow]
      rw [map_class_eq E liftExponent same, map_pow, map_pow, ← step, ← pow_mul, pow_succ' n k]
  have eight := iter 8
  rw [show liftExponent^8 = 1 by decide, one_ideal] at eight
  have h8 : (n : ZMod 7)^8 = 1 := by
    have h : n^8 ≡ 1 [MOD 7] := by
      rw [← ox, ← pow_eq_pow_iff_modEq]
      exact eight.symm.trans (pow_one x).symm
    simpa using (ZMod.natCast_eq_natCast_iff (n^8) 1 7).mpr h
  have h4 := (by decide : ∀ r : ZMod 7, r^8 = 1 → r^4 = 1) n h8
  have eq : n^4 ≡ 1 [MOD 7] :=
    (ZMod.natCast_eq_natCast_iff (n^4) 1 7).mp (by simpa using h4)
  rw [← show liftExponent^4 = exponent by decide, iter]
  exact (pow_eq_pow_of_modEq eq killed).trans (pow_one x)

/-- For the conductor-287 descent it suffices to test ideals inverted by j. -/
def NoInvertedSevenClasses : Prop :=
  ∀ I : (FI E)ˣ, (ClassGroup.mk E I)^7 = 1 →
    ringEquivOfRingEquiv E E (jO E) (I : FI E) = (I : FI E)⁻¹ →
    ClassGroup.mk E I = 1

theorem criterion_of_not_dvd (small : ¬49 ∣ classNumber E) : NoInvertedSevenClasses E := by
  intro I killed inverted
  have fixed := fixed_of_not_dvd E small I killed
  have hi : onUnitIdeal E exponent I = I⁻¹ := by
    apply Units.ext
    rw [Units.val_inv_eq_inv_val]
    exact inverted
  rw [hi, map_inv] at fixed
  have square : ClassGroup.mk E I ^ 2 = 1 := by
    rw [sq]
    exact inv_eq_iff_mul_eq_one.mp fixed
  rwa [show 7 = 2*3+1 by decide, pow_succ, pow_mul, square, one_pow, one_mul] at killed

#print axioms fixed_of_not_dvd
#print axioms criterion_of_not_dvd

end
end Proofs.Beal.FortyOneClassBound
