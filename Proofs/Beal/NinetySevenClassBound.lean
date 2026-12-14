module

public import Proofs.Beal.NinetySevenNegativeUnits
public import Mathlib.NumberTheory.NumberField.ClassNumber
import all Proofs.Beal.SeventeenCyclotomicUnitIndex
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-! # A sufficient class-number bound for the exponent-97 descent -/

@[expose] public section
namespace Proofs.Beal.NinetySevenClassBound

open NumberField FractionalIdeal NinetySevenGlobalCharacter NinetySevenRotation NinetySevenSaturation
open NinetySevenCharacterIdeal (E O FI NoInvertedFiveClasses)
open NinetySevenCircularUnits (U factor realFactor torsionGen basisUnit basisWord representatives)
open scoped nonZeroDivisors
open Equiv.Perm
noncomputable section
set_option maxRecDepth 5000

section Orbit
variable {A : Type*} [CommGroup A]
/-- Fifth torsion inverted by the sixteenth power of the chosen automorphism. -/
def minusGroup (f : MulAut A) : Subgroup A where
  carrier := {x | x^5 = 1 ∧ (f^16) x = x⁻¹}
  one_mem' := by simp
  mul_mem' := by
    rintro x y ⟨hx, fx⟩ ⟨hy, fy⟩
    exact ⟨by rw [mul_pow, hx, hy, one_mul], by rw [map_mul, fx, fy, mul_inv]⟩
  inv_mem' := by
    rintro x ⟨hx, fx⟩
    exact ⟨by rw [inv_pow, hx, inv_one], by rw [map_inv, fx]⟩

private def step (f : MulAut A) (x : minusGroup f) : minusGroup f :=
  ⟨f x, by
    obtain ⟨hx, fx⟩ := x.property
    constructor
    · rw [← map_pow, hx, map_one]
    · change f ((f^16) (x:A)) = (f (x:A))⁻¹
      rw [fx, map_inv]⟩

private def rotate [Finite A] (f : MulAut A) : Equiv.Perm (minusGroup f) :=
  Equiv.ofBijective (step f) (Finite.injective_iff_bijective.mp
    (fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))))

private theorem rotate_pow [Finite A] (f : MulAut A) (n : ℕ) (x : minusGroup f) :
    (((rotate f ^ n) x : minusGroup f) : A) = (f ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ' (rotate f), pow_succ' f]
    exact congrArg f ih

private theorem sixteen_fixed [Finite A] (f : MulAut A) (x : minusGroup f)
    (h : (rotate f ^ 16) x = x) : x = 1 := by
  have i : (x:A)⁻¹ = x := x.property.2.symm.trans ((rotate_pow f 16 x).symm.trans (congrArg Subtype.val h))
  have two : (x:A)^2 = 1 := (pow_two (x:A)).trans
    ((congrArg (fun t => t*(x:A)) i.symm).trans (inv_mul_cancel _))
  apply Subtype.ext
  calc
    (x:A) = ((x:A)^2)^2*(x:A) := by rw [two]; simp
    _ = 1 := by simpa only [← pow_mul, ← pow_succ] using x.property.1

private theorem orbit_count [Finite A] (f : MulAut A) : 32 ∣ Nat.card (minusGroup f) - 1 := by
  classical
  let S := minusGroup f
  let _ := Fintype.ofFinite S
  let p := rotate f
  have p32 : p^32 = 1 := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change (((rotate f ^ 32) x : minusGroup f) : A) = (x:A)
    rw [rotate_pow, show 32 = 16+16 by decide, pow_add, MulAut.mul_apply, x.property.2, map_inv,
      x.property.2, inv_inv]
  have support : p.support = Finset.univ.erase 1 := by
    ext x
    simp only [mem_support, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro moved rfl
      exact moved (Subtype.ext (map_one f))
    · intro ne same
      exact ne (sixteen_fixed f x (pow_apply_eq_self_of_apply_eq_self same 16))
  have lengths (n : ℕ) (hn : n ∈ p.cycleType) : 32 ∣ n := by
    have dn := (dvd_of_mem_cycleType hn).trans (orderOf_dvd_of_pow_eq_one p32)
    have not16 : ¬ n ∣ 16 := by
      intro d
      obtain ⟨c, hc, len⟩ := Multiset.mem_map.mp (show n ∈ p.cycleFactorsFinset.val.map
        (Finset.card ∘ Equiv.Perm.support) from hn)
      have belong : c ∈ p.cycleFactorsFinset := hc
      obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp belong).1.nonempty_support
      have curve := (p.eq_cycleOf_of_mem_cycleFactorsFinset_iff c belong x).2 hx
      change c.support.card = n at len
      have div : (p.cycleOf x).support.card ∣ 16 := by rwa [← curve, len]
      have h := p.pow_mod_card_support_cycleOf_self_apply 16 x
      rw [Nat.mod_eq_zero_of_dvd div, pow_zero] at h
      have eq := sixteen_fixed f x h.symm
      have ge : p x ≠ x := by
        rw [← (mem_cycleFactorsFinset_iff.mp belong).2 x hx]
        exact mem_support.mp hx
      exact ge (eq ▸ Subtype.ext (map_one f))
    have bound := Nat.le_of_dvd (by decide : 0 < 32) dn
    interval_cases n <;> first | decide | contradiction
  have all := Multiset.dvd_sum lengths
  rw [sum_cycleType, support, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at all
  simpa only [Nat.card_eq_fintype_card] using all


/-- A nonidentity fifth-torsion class inverted by the sixteenth power forces
at least eight factors of five in the order of the class group. -/
theorem orbit_bound [Finite A] (f : MulAut A) {x : A} (ne : x ≠ 1)
    (fifth : x^5 = 1) (neg : (f^16) x = x⁻¹) : 5^8 ∣ Nat.card A := by
  let S := minusGroup f
  have nontrivial : Nontrivial S := ⟨⟨⟨x, fifth, neg⟩, 1, fun h => ne (congrArg Subtype.val h)⟩⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have pg : IsPGroup 5 S := fun a => ⟨1, by rw [pow_one]; exact Subtype.ext a.property.1⟩
  obtain ⟨r, card⟩ := IsPGroup.iff_card.mp pg
  obtain ⟨k, hk⟩ := orbit_count f
  change Nat.card S - 1 = 32*k at hk
  rw [card] at hk
  have pos : 0 < 5^r := by positivity
  have cast := congrArg (fun n : ℕ => (n : ZMod 32)) (show 5^r = 32*k+1 by omega)
  push_cast at cast
  have unity : (5 : ZMod 32)^r = 1 := by
    simpa only [show (32 : ZMod 32) = 0 by decide, zero_mul, zero_add] using cast
  have prim : IsPrimitiveRoot (5 : ZMod 32) 8 := by
    refine IsPrimitiveRoot.mk_of_lt _ (by decide) NinetySevenCircularResidues.orbit_arithmetic.2.2.1 ?_
    intro n hn lt
    exact NinetySevenCircularResidues.orbit_arithmetic.2.2.2 ⟨n, lt⟩ hn
  have div := prim.dvd_of_pow_eq_one r unity
  have nz : r ≠ 0 := by
    rintro rfl
    exact (Nat.ne_of_gt (Finite.one_lt_card (α := S))) (card.trans (pow_zero 5))
  have bound := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) div
  exact (card ▸ pow_dvd_pow 5 bound).trans S.card_subgroup_dvd_card

end Orbit

private abbrev G := (ZMod 485)ˣ
private def sigma (a : G) := (IsCyclotomicExtension.Rat.galEquivZMod 485 E).symm a
private def sigmaO (a : G) := RingOfIntegers.mapRingEquiv (sigma a).toRingEquiv
private def onUnitIdeal (a : G) : FIˣ ≃* FIˣ :=
  Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv E E (sigmaO a)).toMulEquiv

private theorem comp_ideal (a b : G) (I : FIˣ) :
    onUnitIdeal (a*b) I=onUnitIdeal a (onUnitIdeal b I) := by
  have comp : sigmaO (a*b)=(sigmaO b).trans (sigmaO a) := by
    apply RingEquiv.ext
    intro v
    apply RingOfIntegers.coe_injective
    change sigma (a*b) _=sigma a (sigma b _)
    rw [sigma,map_mul]
    rfl
  apply Units.ext
  change ringEquivOfRingEquiv E E (sigmaO (a*b)) _=_
  rw [comp,ringEquivOfRingEquiv_trans_apply E E E]
  rfl

private theorem one_ideal (I : FIˣ) : onUnitIdeal 1 I=I := by
  have one : sigmaO 1=RingEquiv.refl O := by
    apply RingEquiv.ext
    intro v
    apply RingOfIntegers.coe_injective
    change sigma 1 _=_
    rw [sigma,map_one]
    rfl
  apply Units.ext
  change ringEquivOfRingEquiv E E (sigmaO 1) _=_
  rw [one,ringEquivOfRingEquiv_refl]
  rfl

/-- Principality is preserved by the induced automorphism of fractional ideals. -/
private theorem map_trivial (a : G) {I : FIˣ} (hi : ClassGroup.mk E I=1) :
    ClassGroup.mk E (onUnitIdeal a I)=1 := by
  rw [ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff] at hi ⊢
  obtain ⟨x,hx⟩ := hi
  use IsFractionRing.ringEquivOfRingEquiv (K:=E) (L:=E) (sigmaO a) x
  change ringEquivOfRingEquiv E E (sigmaO a) (I:FI)=_
  rw [hx,ringEquivOfRingEquiv_spanSingleton]

private theorem mk_onto : Function.Surjective (ClassGroup.mk E : FIˣ →* ClassGroup O) :=
  ClassGroup.induction E (fun I => ⟨I, rfl⟩)

private def classMap (g : G) : ClassGroup O →* ClassGroup O :=
  (ClassGroup.mk E).liftOfSurjective mk_onto
    ⟨(ClassGroup.mk E).comp (onUnitIdeal g).toMonoidHom, by intro I h; exact map_trivial g h⟩

private theorem classMap_mk (g : G) (I : FIˣ) :
    classMap g (ClassGroup.mk E I) = ClassGroup.mk E (onUnitIdeal g I) :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

/-- The cyclotomic Galois action on the ideal class group. -/
private def classAut (g : G) : MulAut (ClassGroup O) where
  toFun := classMap g
  invFun := classMap g⁻¹
  left_inv := ClassGroup.induction E (fun I => by
    rw [classMap_mk, classMap_mk, ← comp_ideal, inv_mul_cancel, one_ideal])
  right_inv := ClassGroup.induction E (fun I => by
    rw [classMap_mk, classMap_mk, ← comp_ideal, mul_inv_cancel, one_ideal])
  map_mul' := (classMap g).map_mul

private theorem classAut_pow_mk (g : G) (n : ℕ) (I : FIˣ) :
    (classAut g ^ n) (ClassGroup.mk E I) = ClassGroup.mk E (onUnitIdeal (g ^ n) I) := by
  induction n with
  | zero => simp only [pow_zero, one_ideal]; rfl
  | succ n ih =>
    rw [pow_succ' (classAut g), pow_succ' g, comp_ideal]
    change classMap g ((classAut g ^ n) (ClassGroup.mk E I)) = _
    rw [ih, classMap_mk]


private def liftExponent : G := ⟨416, 246, by decide, by decide⟩

theorem criterion (bound : ¬ 5^8 ∣ classNumber E) : NoInvertedFiveClasses := by
  intro I fifth inverted
  by_contra ne
  have neg : (classAut liftExponent ^ 16) (ClassGroup.mk E I) = (ClassGroup.mk E I)⁻¹ := by
    rw [classAut_pow_mk, show liftExponent^16 = exponent by decide +kernel, ← map_inv]
    apply congrArg (ClassGroup.mk E)
    apply Units.ext
    rw [Units.val_inv_eq_inv_val]
    exact inverted
  have div := orbit_bound (classAut liftExponent) ne fifth neg
  exact bound (by simpa only [Nat.card_eq_fintype_card, classNumber] using div)

/-- All primitive full-conductor factors and the torsion units. -/
def orbitUnits : Subgroup U :=
  Subgroup.closure (Set.range fun a : {a : ZMod 485 // a.val.Coprime 485} => factor a a.property) ⊔
    NumberField.Units.torsion E

private theorem factor_mem (a : ZMod 485) (ha : a.val.Coprime 485) : factor a ha ∈ orbitUnits :=
  (le_sup_left : _ ≤ orbitUnits) (Subgroup.subset_closure ⟨⟨a,ha⟩, rfl⟩)

private theorem basis_mem (h : NinetySevenCircularResidues.H) : basisUnit h ∈ orbitUnits := by
  rw [basisUnit]
  split
  · apply (le_sup_right : NumberField.Units.torsion E ≤ orbitUnits)
    apply (CommGroup.mem_torsion _).mpr
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨485, by decide, Units.ext ?_⟩
    simp only [torsionGen, Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one]
    exact NinetySevenCircularUnits.primitive.pow_eq_one
  · exact orbitUnits.mul_mem (factor_mem _ _) (factor_mem _ _)

theorem index_prime_to_five : ¬ 5 ∣ orbitUnits.index := by
  rw [Subgroup.index_eq_card]
  apply SeventeenCyclotomicUnitIndex.card_prime_to_five
  intro q
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective orbitUnits q
  obtain ⟨e,w,hu⟩ := representatives u
  have mem : basisWord e ∈ orbitUnits := orbitUnits.prod_mem fun i _ => orbitUnits.pow_mem (basis_mem i) _
  use QuotientGroup.mk' orbitUnits w
  have trivial : QuotientGroup.mk' orbitUnits (basisWord e) = 1 := (QuotientGroup.eq_one_iff _).mpr mem
  rw [hu, map_mul, map_pow, trivial]
  exact (_root_.one_mul ((QuotientGroup.mk' orbitUnits w)^5)).symm

/-- The candidate analytic multiplier for this exact choice of orbit units. -/
def multiplier : ℕ := 159649113089180790852315086705349601895257440511659018961668571605468521557376718944803125

theorem criterion_of_index_formula (formula : classNumber E = multiplier * orbitUnits.index) :
    NoInvertedFiveClasses := by
  apply criterion
  rw [formula]
  intro div
  let k := multiplier / 5^5
  have eq : multiplier = 5^5 * k := by decide +kernel
  rw [eq, mul_assoc, show 5^8 = 5^5 * 5^3 by decide] at div
  have d : 5^3 ∣ k * orbitUnits.index := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5^5) div
  have five := dvd_trans (by decide : 5 ∣ 5^3) d
  exact index_prime_to_five (((by decide : Nat.Prime 5).dvd_mul.mp five).resolve_left (by decide +kernel))

theorem obstruction (bound : ¬ 5^8 ∣ classNumber E) (b : Branch) (m : ℕ) (q : CurveGroup b)
    (divided : (5^m : ℕ) • q ∈ Set.range (loc b))
    (fixed : conjugateValue (character b q) = character b q) : character b q = 0 :=
  NinetySevenNegativeUnits.obstruction (criterion bound) b m q divided fixed

end
end Proofs.Beal.NinetySevenClassBound
