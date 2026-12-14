module

public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.NumberField.ClassNumber

/-! # Norm detection on a prime torsion ideal class -/

@[expose] public section
namespace Proofs.Beal.RelativeClassNorm

open scoped nonZeroDivisors

variable (R S : Type*) [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

/-- The relative ideal norm on the monoid of nonzero integral ideals. -/
noncomputable def normIdeal : (Ideal S)⁰ →* (Ideal R)⁰ where
  toFun I := ⟨Ideal.relNorm R I.1, mem_nonZeroDivisors_iff_ne_zero.mpr <|
    Ideal.relNorm_eq_bot_iff.not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp I.2)⟩
  map_one' := Subtype.ext (map_one (Ideal.relNorm R))
  map_mul' I J := Subtype.ext (map_mul (Ideal.relNorm R) I.1 J.1)

private theorem respects {I J : (Ideal S)⁰} (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    ClassGroup.mk0 (normIdeal R S I) = ClassGroup.mk0 (normIdeal R S J) := by
  obtain ⟨x,y,hx,hy,eq⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  apply ClassGroup.mk0_eq_mk0_iff.mpr
  refine ⟨Algebra.intNorm R S x, Algebra.intNorm R S y, ?_, ?_, ?_⟩
  · exact Algebra.intNorm_ne_zero.mpr hx
  · exact Algebra.intNorm_ne_zero.mpr hy
  · change Ideal.span {Algebra.intNorm R S x} * Ideal.relNorm R I.1 =
        Ideal.span {Algebra.intNorm R S y} * Ideal.relNorm R J.1
    simpa only [map_mul, Ideal.relNorm_singleton] using congrArg (Ideal.relNorm R) eq

/-- Compute the norm class from a chosen nonzero integral representative. -/
noncomputable def onClass (A : ClassGroup S) : ClassGroup R :=
  ClassGroup.mk0 (normIdeal R S (ClassGroup.mk0_surjective A).choose)

private theorem onClass_mk0 (I : (Ideal S)⁰) :
    onClass R S (ClassGroup.mk0 I) = ClassGroup.mk0 (normIdeal R S I) :=
  respects R S (ClassGroup.mk0_surjective (ClassGroup.mk0 I)).choose_spec

/-- The norm on ideal classes, induced by the norm on integral representatives. -/
noncomputable def norm : ClassGroup S →* ClassGroup R where
  toFun := onClass R S
  map_one' := by simpa only [map_one] using onClass_mk0 R S (1 : (Ideal S)⁰)
  map_mul' A B := by
    obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective A
    obtain ⟨J,rfl⟩ := ClassGroup.mk0_surjective B
    rw [← map_mul, onClass_mk0, map_mul, map_mul, onClass_mk0, onClass_mk0]

theorem norm_mk0 (I : (Ideal S)⁰) :
    norm R S (ClassGroup.mk0 I) = ClassGroup.mk0 (normIdeal R S I) := onClass_mk0 R S I

theorem norm_extend (A : ClassGroup R) :
    norm R S (ClassGroup.extendedHom R S A) = A ^ Module.finrank R S := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective A
  rw [ClassGroup.extendedHom_mk0, norm_mk0, ← map_pow]
  exact congrArg ClassGroup.mk0 (Subtype.ext (Ideal.relNorm_algebraMap S I.1))

/-- If the lower class group has prime order and its square does not divide the upper
class number, the norm detects triviality on classes annihilated by that prime. -/
theorem eq_one_of_norm {p : ℕ} (hp : Nat.Prime p)
    (lower : Nat.card (ClassGroup R) = p)
    (upper : ¬ p ^ 2 ∣ Nat.card (ClassGroup S))
    (degree : p.Coprime (Module.finrank R S)) (A : ClassGroup S)
    (power : A ^ p = 1) (hn : norm R S A = 1) : A = 1 := by
  let f := norm R S
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨y,hy⟩ := ((lower ▸ degree : (Nat.card (ClassGroup R)).Coprime
      (Module.finrank R S)).pow_left_bijective (G := ClassGroup R)).surjective x
    exact ⟨ClassGroup.extendedHom R S y, (norm_extend R S y).trans hy⟩
  have size : Nat.card f.ker * p = Nat.card (ClassGroup S) := by
    rw [← lower, Subgroup.card_ker_mul_card_of_surjective onto]
  have cop : (Nat.card f.ker).Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    apply upper
    rw [← size, pow_two]
    exact Nat.mul_dvd_mul hd (dvd_refl p)
  let x : f.ker := ⟨A,hn⟩
  have ep : x ^ p = 1 := Subtype.ext power
  have trivial : x = 1 := (cop.pow_left_bijective (G := f.ker)).injective
    (ep.trans (one_pow p).symm)
  exact congrArg Subtype.val trivial

open NumberField

/-- An ideal in the upper number field is principal if its prime power and its
relative norm are principal, under the class-number and degree conditions. -/
theorem isPrincipal_of_norm (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {p : ℕ} (hp : Nat.Prime p) (lower : classNumber K = p)
    (upper : ¬ p ^ 2 ∣ classNumber L) (degree : p.Coprime (Module.finrank K L))
    (I : (Ideal (𝓞 L))⁰) (power : (I.1 ^ p).IsPrincipal)
    (hn : (Ideal.relNorm (𝓞 K) I.1).IsPrincipal) : I.1.IsPrincipal := by
  apply (ClassGroup.mk0_eq_one_iff I.2).mp
  apply eq_one_of_norm (𝓞 K) (𝓞 L) hp
  · simpa only [Nat.card_eq_fintype_card, classNumber] using lower
  · simpa only [Nat.card_eq_fintype_card, classNumber] using upper
  · rwa [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L] at degree
  · rw [← map_pow, ClassGroup.mk0_eq_one_iff]
    exact power
  · rw [norm_mk0, ClassGroup.mk0_eq_one_iff]
    exact hn

end Proofs.Beal.RelativeClassNorm
