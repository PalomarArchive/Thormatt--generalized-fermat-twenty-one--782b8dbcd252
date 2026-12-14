module

public import Proofs.Beal.VariableFields
import Mathlib.Tactic

/-! # A square root of inversion on the conductor-91 classes

When the q-primary subgroup has order at most q, every automorphism
acts on it by a scalar. A square of an automorphism cannot invert a
nonzero class when minus one is a nonsquare modulo q. This argument
allows a single factor of seven in the conductor-91 class number.
-/

@[expose] public section
namespace Proofs.Beal.Variable91ClassBound

open NumberField FractionalIdeal VariableDetection
open VariableQuotient (FI)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 900000

variable {q : ℕ} [Fact q.Prime]

private theorem cyclic {C : Type*} [CommGroup C] [Finite C]
    (small : ¬q*q ∣ Nat.card C) {x y : C} (ox : orderOf x = q) (hy : y^q = 1) :
    ∃ n : ℕ, x^n = y := by
  let H := Subgroup.zpowers x
  have hc : Nat.card H = q := (Nat.card_zpowers x).trans ox
  have hi : ¬q ∣ H.index := by
    rintro ⟨k,hk⟩
    apply small
    exact ⟨k, by rw [← H.card_mul_index,hc,hk,mul_assoc]⟩
  let f := QuotientGroup.mk' H
  have h : f y = 1 := by
    by_contra ne
    have oq : orderOf (f y) = q := orderOf_eq_prime (by rw [← map_pow,hy,map_one]) ne
    apply hi
    rw [Subgroup.index_eq_card,← oq]
    exact orderOf_dvd_natCard _
  exact mem_powers_iff_mem_zpowers.mpr ((QuotientGroup.eq_one_iff (N := H) y).mp h)

variable {E : Type*} [Field E] [NumberField E]

private def act (σ : E ≃+* E) : (FI E)ˣ ≃* (FI E)ˣ :=
  Units.mapEquiv (ringEquivOfRingEquiv E E (RingOfIntegers.mapRingEquiv σ)).toMulEquiv

private theorem twice (σ : E ≃+* E) (I : (FI E)ˣ) :
    act σ (act σ I) = act (σ.trans σ) I := by
  have e : RingOfIntegers.mapRingEquiv (σ.trans σ) =
      (RingOfIntegers.mapRingEquiv σ).trans (RingOfIntegers.mapRingEquiv σ) := by
    ext
    rfl
  apply Units.ext
  change _ = ringEquivOfRingEquiv E E (RingOfIntegers.mapRingEquiv (σ.trans σ)) _
  rw [e,ringEquivOfRingEquiv_trans_apply E E E]
  rfl

private theorem principal (σ : E ≃+* E) {I : (FI E)ˣ} (hi : ClassGroup.mk E I = 1) :
    ClassGroup.mk E (act σ I) = 1 := by
  rw [ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff] at hi ⊢
  obtain ⟨x,hx⟩ := hi
  use IsFractionRing.ringEquivOfRingEquiv (K:=E) (L:=E) (RingOfIntegers.mapRingEquiv σ) x
  change ringEquivOfRingEquiv E E (RingOfIntegers.mapRingEquiv σ) (I:FI E) = _
  rw [hx,ringEquivOfRingEquiv_spanSingleton]

/-- Inversion is impossible on a nontrivial class killed by q. -/
theorem of_square (nonsquare : ∀ r : ZMod q, r^2 + 1 ≠ 0)
    (small : ¬q*q ∣ classNumber E) {j : E ≃+* E} (σ : E ≃+* E)
    (square : σ.trans σ = j) : NoInvertedClasses q j := by
  intro I killed inverted
  by_contra ne
  let x := ClassGroup.mk E I
  have ox : orderOf x = q := orderOf_eq_prime killed ne
  have hs : ¬q*q ∣ Nat.card (ClassGroup (𝓞 E)) := by
    simpa only [Nat.card_eq_fintype_card,classNumber] using small
  have hy : ClassGroup.mk E (act σ I)^q = 1 := by
    rw [← map_pow,← map_pow]
    exact principal σ (I := I^q) (by rw [map_pow,killed])
  obtain ⟨n,step⟩ := cyclic hs ox hy
  have hclass : ClassGroup.mk E (I^n / act σ I) = 1 := by
    rw [map_div,map_pow]
    exact div_eq_one.mpr step
  have iter := principal σ hclass
  have inv : act j I = I⁻¹ := Units.ext (by rw [Units.val_inv_eq_inv_val]; exact inverted)
  rw [map_div,map_div,div_eq_one,map_pow,map_pow,← step,← pow_mul,twice,square,inv,map_inv] at iter
  have hpow : x^(n^2+1) = 1 := by
    rw [pow_succ,sq,iter]
    exact inv_mul_cancel x
  have hd : q ∣ n^2+1 := ox ▸ orderOf_dvd_of_pow_eq_one hpow
  exact nonsquare n (by simpa using (ZMod.natCast_eq_zero_iff _ q).mpr hd)

scoped instance : Fact (Nat.Prime 13) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Eight is a square root of minus one modulo 13 and is one modulo 7. -/
def root : (ZMod (13*7))ˣ := ⟨8,57,by decide,by decide⟩

theorem root_square : root * root = VariableFields.exponent (by decide : 7 < 13) := by
  apply Units.ext
  change (8:ZMod (13*7))*8 = VariableFields.residue (by decide : 7 < 13)
  decide +kernel

theorem class_bound [IsCyclotomicExtension {13*7} ℚ E] (small : ¬49 ∣ classNumber E) :
    NoInvertedClasses 7 (VariableFields.j E (by decide : 7 < 13)) := by
  let σ := (IsCyclotomicExtension.Rat.galEquivZMod (13*7) E).symm root
  apply of_square (by decide) small σ.toRingEquiv
  rw [VariableFields.j,VariableFields.sigma,← root_square,map_mul]
  rfl

#print axioms of_square
#print axioms root_square
#print axioms class_bound

end
end Proofs.Beal.Variable91ClassBound
