module

public import Proofs.Beal.FortyOneClassNumber
public import Proofs.Beal.FortyOneTransfer
import Mathlib.Tactic

/-! # Unconditional integer reduction for the signature (41,41,7)

The full class number has one factor of seven, but none survives in
the conductor-41 field or in the inverted part used for descent.
The signed integer equation now gives the three genus-three alternatives
without an outstanding class or unit assumption.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneReduction

open NumberField FortyOneRealFactor FortyOneDescent
open FortyOneZeta (E)
open FortyOneClassNumber (class_number_sevens)
noncomputable section
set_option maxRecDepth 4000

/-- The class bound applies in any realization of the conductor field. -/
theorem class_bound (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {287} ℚ L] : 7 ∣ classNumber L ∧ ¬49 ∣ classNumber L := by
  let eq := IsCyclotomicExtension.algEquiv {287} ℚ L E
  have he : classNumber L = classNumber E := Fintype.card_congr
    (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv eq.toRingEquiv)).toEquiv
  rw [he]
  exact class_number_sevens

theorem no_inverted_classes (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {287} ℚ L] : FortyOneClassBound.NoInvertedSevenClasses L :=
  FortyOneClassBound.criterion_of_not_dvd L (class_bound L).2

theorem class_number_41 : ¬7 ∣ classNumber C41 :=
  FortyOneTransfer.prime_class_bound E class_number_sevens.2

theorem real_class_number : Nat.Coprime 7 (classNumber K) :=
  FortyOneInteger.real_classes class_number_41

/-- For each primitive signed solution, the seventh root in the real
cyclotomic field is an algebraic integer. -/
theorem three_branches {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^41+b^41=c^7) (hn : a*b*c ≠ 0) :
    IsCoprime a b ∧ ∃ (u : ℤ) (y : O), u ≠ 0 ∧ y ≠ 0 ∧
      (Axis a b u y ∨ Unramified a b u y ∨ Ramified a b u y) :=
  FortyOneInteger.descent class_number_41 hg he hn

private theorem forty_one {a b c : ℤ} (he : a^41+b^41=c^7) (hc : (41:ℤ) ∣ c) :
    (41:ℤ) ∣ a+b := by
  let : Fact (Nat.Prime 41) := ⟨by decide⟩
  have h := congrArg (fun z : ℤ => (z : ZMod 41)) he
  rw [Int.cast_add, Int.cast_pow, Int.cast_pow, Int.cast_pow,
    (ZMod.intCast_zmod_eq_zero_iff_dvd c 41).mpr hc, zero_pow (by decide)] at h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (a+b) 41).mp
  rw [Int.cast_add]
  simpa only [ZMod.pow_card] using h

private theorem seven {a b c : ℤ} (he : a^41+b^41=c^7) (hs : (7:ℤ) ∣ a+b) :
    (7:ℤ) ∣ c := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := congrArg (fun z : ℤ => (z : ZMod 7)) he
  rw [Int.cast_add, Int.cast_pow, Int.cast_pow, Int.cast_pow] at h
  have hs' := (ZMod.intCast_zmod_eq_zero_iff_dvd (a+b) 7).mpr hs
  rw [Int.cast_add] at hs'
  rw [eq_neg_of_add_eq_zero_left hs', show (-(b:ZMod 7))^41 = -((b:ZMod 7)^41)
    from (by decide : Odd 41).neg_pow _, neg_add_cancel] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd c 7).mp (eq_zero_of_pow_eq_zero h.symm)

/-- A constraint entirely over the integers. On a diagonal the rational
sum is divisible by at least 7⁷. If 41 divides c it also contributes 41⁶. -/
theorem integer_obstruction {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^41+b^41=c^7) (hn : a*b*c ≠ 0) :
    ((49:ℤ) ∣ a*b ∧ ¬(7:ℤ) ∣ c ∧ ¬(41:ℤ) ∣ c) ∨
    ((7:ℤ) ∣ c ∧ ¬(7:ℤ) ∣ a*b ∧ (7:ℤ)^7 ∣ a+b ∧
      ((41:ℤ) ∣ c → (41:ℤ)^6*7^7 ∣ a+b)) := by
  obtain ⟨hab,u,y,_,_,branches⟩ := three_branches hg he hn
  rcases branches with ax|un|ra
  · refine Or.inl ⟨ax.2.1, ?_, mt (forty_one he) ax.1⟩
    have hp : Prime (7 : ℤ) := by norm_num
    intro hc
    have h := (by decide : (7:ℤ) ∣ 49).trans ax.2.1
    have hc7 := hc.trans (dvd_pow_self _ (by decide : 7 ≠ 0))
    rw [← he] at hc7
    rcases hp.dvd_or_dvd h with ha|hb
    · have hb := hp.dvd_of_dvd_pow ((dvd_add_right (ha.trans
        (dvd_pow_self _ (by decide : 41 ≠ 0)))).mp hc7)
      exact hp.not_isUnit (hab.isUnit_of_dvd' ha hb)
    · have ha := hp.dvd_of_dvd_pow ((dvd_add_left (hb.trans
        (dvd_pow_self _ (by decide : 41 ≠ 0)))).mp hc7)
      exact hp.not_isUnit (hab.isUnit_of_dvd' ha hb)
  · obtain ⟨h41,hd,hu,hp,hs,_⟩ := un
    refine Or.inr ⟨seven he ((by decide : (7:ℤ) ∣ 49).trans hd),hp,?_,
      fun hc => False.elim (h41 (forty_one he hc))⟩
    rw [hs]
    exact pow_dvd_pow_of_dvd hu _
  · obtain ⟨_,hd,hu,hp,hs,_⟩ := ra
    have scale : (41:ℤ)^6*7^7 ∣ a+b := by
      rw [hs]
      exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hu _)
    exact Or.inr ⟨seven he ((by decide : (7:ℤ) ∣ 49).trans hd),hp,
      (dvd_mul_left _ _).trans scale,fun _ => scale⟩

#print axioms class_bound
#print axioms no_inverted_classes
#print axioms class_number_41
#print axioms real_class_number
#print axioms three_branches
#print axioms integer_obstruction

end
end Proofs.Beal.FortyOneReduction
