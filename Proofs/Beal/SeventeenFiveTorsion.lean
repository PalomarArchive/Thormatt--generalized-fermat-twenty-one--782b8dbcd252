module

public import Proofs.Beal.Seventeen
import all Proofs.Beal.SeventeenClassCriterion
import all Proofs.Beal.SeventeenClassNumber
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Fourth powers on cyclotomic ideal classes killed by five -/

@[expose] public section
namespace Proofs.Beal.SeventeenFiveTorsion

open NumberField SeventeenConductorSupport SeventeenDescentIdeal SeventeenStickelberger
open SeventeenClassCriterion
noncomputable section

abbrev fiveTorsion (A : Type*) [CommGroup A] := (powMonoidHom (α := A) 5).ker

private theorem fifth {A : Type*} [CommGroup A] (x : fiveTorsion A) : x ^ 5 = 1 :=
  Subtype.ext x.property

/-- All fourth powers of automorphisms fix a cyclic subgroup of elements killed by five. -/
theorem fourth_fixes {A : Type*} [CommGroup A] [Finite A] [IsCyclic (fiveTorsion A)]
    (f : MulAut A) {x : A} (hx : x ^ 5 = 1) : (f ^ 4) x = x := by
  let S := fiveTorsion A
  let lift (g : MulAut A) (s : S) : S :=
    ⟨g s, show (g (s : A)) ^ 5 = 1 by rw [← map_pow, show (s : A) ^ 5 = 1 from s.property, map_one]⟩
  let r : MulAut S := {
    toFun := lift f
    invFun := lift f.symm
    left_inv := fun s => Subtype.ext (f.symm_apply_apply _)
    right_inv := fun s => Subtype.ext (f.apply_symm_apply _)
    map_mul' := fun a b => Subtype.ext (map_mul f (a : A) b) }
  obtain ⟨b, hb⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := S)
  have card : Nat.card S ∣ 5 := hb ▸ orderOf_dvd_iff_pow_eq_one.mpr (fifth b)
  have div : Nat.card (MulAut S) ∣ 4 := by
    rw [IsCyclic.card_mulAut]
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp card with h | h <;> rw [h] <;> decide
  have r4 := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard r).trans div)
  exact congrArg Subtype.val (DFunLike.congr_fun r4 (⟨x, hx⟩ : S))

theorem mk_onto : Function.Surjective (ClassGroup.mk E : FIˣ →* ClassGroup O) :=
  ClassGroup.induction E (fun I => ⟨I, rfl⟩)

def classMap (g : G) : ClassGroup O →* ClassGroup O :=
  (ClassGroup.mk E).liftOfSurjective mk_onto
    ⟨(ClassGroup.mk E).comp (onUnitIdeal g).toMonoidHom, by intro I h; exact SeventeenClassCriterion.map_trivial g h⟩

private theorem classMap_mk (g : G) (I : FIˣ) :
    classMap g (ClassGroup.mk E I) = ClassGroup.mk E (onUnitIdeal g I) :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

/-- The cyclotomic Galois action on the ideal class group. -/
def classAut (g : G) : MulAut (ClassGroup O) where
  toFun := classMap g
  invFun := classMap g⁻¹
  left_inv := ClassGroup.induction E (fun I => by
    rw [classMap_mk, classMap_mk, ← comp_ideal, inv_mul_cancel, one_ideal])
  right_inv := ClassGroup.induction E (fun I => by
    rw [classMap_mk, classMap_mk, ← comp_ideal, mul_inv_cancel, one_ideal])
  map_mul' := (classMap g).map_mul

theorem classAut_pow_mk (g : G) (n : ℕ) (I : FIˣ) :
    (classAut g ^ n) (ClassGroup.mk E I) = ClassGroup.mk E (onUnitIdeal (g ^ n) I) := by
  induction n with
  | zero => simp only [pow_zero, one_ideal]; rfl
  | succ n ih =>
    rw [pow_succ' (classAut g), pow_succ' g, comp_ideal]
    change classMap g ((classAut g ^ n) (ClassGroup.mk E I)) = _
    rw [ih, classMap_mk]

/-- The condition only concerns the rank of the subgroup killed by five. -/
theorem criterion_of_cyclic (cyclic : IsCyclic (fiveTorsion (ClassGroup O))) :
    NoInvertedFiveTorsion := by
  let two : G := ⟨2, 43, by decide, by decide⟩
  intro I hx hinv
  have fixed := fourth_fixes (classAut two) hx
  rw [classAut_pow_mk, show two ^ 4 = exponent by decide, hinv] at fixed
  have sq : ClassGroup.mk E I ^ 2 = 1 := by
    rw [pow_two]
    exact (congrArg (fun t => t * ClassGroup.mk E I) fixed.symm).trans (inv_mul_cancel _)
  calc
    ClassGroup.mk E I = (ClassGroup.mk E I ^ 2)^2 * ClassGroup.mk E I := by rw [sq]; simp
    _ = 1 := by simpa only [← pow_mul, ← pow_succ] using hx

/-- In the conductor-85 field there are exactly five ideal classes killed by five. -/
theorem card_five_torsion : Nat.card (fiveTorsion (ClassGroup O)) = 5 := by
  let C := ClassGroup O
  have size : Nat.card C = 6205 * SeventeenCyclotomicUnitIndex.orbitUnits.index := by
    simpa only [C, Nat.card_eq_fintype_card, classNumber] using Seventeen.class_index
  have small : ¬25 ∣ Nat.card C := by
    rw [size]
    rintro ⟨k, hk⟩
    exact SeventeenCyclotomicUnitIndex.index_prime_to_five (by omega)
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have divides : 5 ∣ Nat.card C := by rw [size]; exact dvd_mul_of_dvd_left (by decide) _
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 5 divides
  have self : g ^ 5 = 1 := hg ▸ pow_orderOf_eq_one g
  have eq : fiveTorsion C = Subgroup.zpowers g := by
    ext x
    constructor
    · intro hx
      exact mem_powers_iff_mem_zpowers.mp (SeventeenClassNumber.fifth_is_power small hg hx)
    · intro hx
      rcases mem_powers_iff_mem_zpowers.mpr hx with ⟨n, rfl⟩
      change (g^n)^5 = 1
      rw [pow_right_comm, self, one_pow]
  change Nat.card (fiveTorsion C) = 5
  rw [eq, Nat.card_zpowers, hg]

/-- Specialization of the cyclic-torsion argument to the actual ideal class group. -/
theorem conductor_criterion : NoInvertedFiveTorsion := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact criterion_of_cyclic (isCyclic_of_prime_card card_five_torsion)

end
end Proofs.Beal.SeventeenFiveTorsion
