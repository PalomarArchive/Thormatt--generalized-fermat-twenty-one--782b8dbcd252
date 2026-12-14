module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.Tactic

/-! # Descent of fixed ideal classes by the relative norm

The extended relative norm of an integral ideal is the product of its
Galois conjugates, including at ramified primes. Thus a fixed class raised
to the extension degree comes from the ground field.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneNorm

open NumberField
open scoped nonZeroDivisors
noncomputable section

variable (L F : Type*) [Field L] [Field F] [NumberField L] [NumberField F]
    [Algebra L F] [IsGalois L F]

local notation "ι" => algebraMap (𝓞 L) (𝓞 F)
local notation "G" => F ≃ₐ[L] F
local notation "act" => fun σ : G => RingOfIntegers.mapRingEquiv (AlgEquiv.toRingEquiv σ)

private theorem element_orbit (a : 𝓞 F) :
    ι (Algebra.intNorm (𝓞 L) (𝓞 F) a) = ∏ σ : G, act σ a := by
  apply IsFractionRing.injective (𝓞 F) F
  rw [← IsScalarTower.algebraMap_apply (𝓞 L) (𝓞 F) F, IsScalarTower.algebraMap_apply (𝓞 L) L F,
    Algebra.algebraMap_intNorm (L := F), Algebra.norm_eq_prod_automorphisms, map_prod]
  rfl

private theorem norm_le_orbit (I : Ideal (𝓞 F)) :
    (Ideal.relNorm (𝓞 L) I).map ι ≤ ∏ σ : G, I.map (act σ) := by
  rw [Ideal.map_relNorm]
  apply Ideal.span_le.mpr
  rintro _ ⟨z, hz, rfl⟩
  change ι (Algebra.intNorm (𝓞 L) (𝓞 F) z) ∈ _
  rw [element_orbit]
  exact Ideal.prod_mem_prod (fun σ _ => Ideal.mem_map_of_mem (act σ) hz)

/-- Extended relative ideal norm as a product of conjugates. -/
theorem ideal_orbit (I : Ideal (𝓞 F)) :
    (Ideal.relNorm (𝓞 L) I).map ι = ∏ σ : G, I.map (act σ) := by
  by_cases iz : I = ⊥
  · rw [iz, Ideal.relNorm_bot, Ideal.map_bot]
    exact (Finset.prod_eq_zero (Finset.mem_univ (1 : G))
      (show Ideal.map (act 1) (⊥ : Ideal (𝓞 F)) = 0 from Ideal.map_bot)).symm
  obtain ⟨a, ha, an⟩ := Submodule.exists_mem_ne_zero_of_ne_bot iz
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr ha)
  have jn : J ≠ ⊥ := by
    intro e
    rw [e, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJ
    exact an hJ
  let N (P : Ideal (𝓞 F)) := (Ideal.relNorm (𝓞 L) P).map ι
  let orb (P : Ideal (𝓞 F)) := ∏ σ : G, P.map (act σ)
  have eq : N I * N J = orb I * orb J := by
    simp only [N, orb, ← Ideal.map_mul, ← map_mul, ← Finset.prod_mul_distrib, ← hJ,
      Ideal.relNorm_singleton, Ideal.map_span, Set.image_singleton, element_orbit,
      Ideal.prod_span_singleton]
  have nj : N J ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 F))).not.mpr
      ((Ideal.relNorm_eq_bot_iff (R := 𝓞 L)).not.mpr jn)
  apply le_antisymm (norm_le_orbit L F I)
  change orb I ≤ N I
  apply Ideal.dvd_iff_le.mp
  apply (mul_dvd_mul_iff_right nj).mp
  apply Ideal.dvd_iff_le.mpr
  exact (Ideal.mul_mono_right (I := orb I) (norm_le_orbit L F J)).trans eq.symm.le

/-- If a class is fixed by every automorphism, its power by the extension
degree is the extension of a class of the ground field. -/
theorem fixed_power (x : ClassGroup (𝓞 F))
    (fixed : ∀ σ : F ≃ₐ[L] F, ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv) x = x) :
    ∃ y : ClassGroup (𝓞 L), ClassGroup.extendedHom (𝓞 L) (𝓞 F) y = x ^ Module.finrank L F := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective x
  let N : (Ideal (𝓞 L))⁰ :=
    ⟨Ideal.relNorm (𝓞 L) I.val, mem_nonZeroDivisors_iff_ne_zero.mpr <|
      Ideal.relNorm_eq_bot_iff.not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp I.2)⟩
  let J (σ : G) : (Ideal (𝓞 F))⁰ :=
    ⟨I.val.map (act σ), mem_nonZeroDivisors_iff_ne_zero.mpr <|
      (Ideal.map_eq_bot_iff_of_injective (act σ).injective).not.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp I.2)⟩
  have prod : ClassGroup.extendedIdeal (𝓞 L) (𝓞 F) N = ∏ σ : G, J σ := by
    apply Subtype.ext
    change (Ideal.relNorm (𝓞 L) I.val).map ι = (nonZeroDivisors (Ideal (𝓞 F))).subtype _
    rw [map_prod, ideal_orbit L F]
    rfl
  have each (σ : G) : ClassGroup.mk0 (J σ) = ClassGroup.mk0 I :=
    (ClassGroup.mulEquiv_mk0 (act σ) I).symm.trans (fixed σ)
  refine ⟨ClassGroup.mk0 N, ?_⟩
  rw [ClassGroup.extendedHom_mk0, prod, map_prod]
  simp only [each, Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card,
    IsGalois.card_aut_eq_finrank]

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- In degree prime to seven, every fixed class killed by seven descends. -/
theorem fixed_lifts (hd : ¬7 ∣ Module.finrank L F) (x : ClassGroup (𝓞 F)) (hx : x^7 = 1)
    (fixed : ∀ σ : F ≃ₐ[L] F, ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv) x = x) :
    ∃ y : ClassGroup (𝓞 L), ClassGroup.extendedHom (𝓞 L) (𝓞 F) y = x := by
  let H := (ClassGroup.extendedHom (𝓞 L) (𝓞 F)).range
  let q := QuotientGroup.mk' H
  have h : q x ^ Module.finrank L F = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (N := H) _).mpr (fixed_power L F x fixed)
  apply (QuotientGroup.eq_one_iff (N := H) x).mp
  by_contra ne
  have ord : orderOf (q x) = 7 := orderOf_eq_prime (by rw [← map_pow, hx, map_one]) ne
  exact hd (ord ▸ orderOf_dvd_of_pow_eq_one h)

/-- When the degree and the class number below are both prime to seven,
every Galois-fixed class killed by seven is trivial. -/
theorem fixed_eq_one (hc : ¬7 ∣ classNumber L) (hd : ¬7 ∣ Module.finrank L F)
    (x : ClassGroup (𝓞 F)) (hx : x^7 = 1)
    (fixed : ∀ σ : F ≃ₐ[L] F, ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv) x = x) :
    x = 1 := by
  obtain ⟨y, hy⟩ := fixed_lifts L F hd x hx fixed
  have h : x ^ classNumber L = 1 := by
    rw [← hy, ← map_pow, classNumber, pow_card_eq_one, map_one]
  by_contra ne
  exact hc (orderOf_eq_prime hx ne ▸ orderOf_dvd_of_pow_eq_one h)

#print axioms ideal_orbit
#print axioms fixed_power
#print axioms fixed_lifts
#print axioms fixed_eq_one

end
end Proofs.Beal.FortyOneNorm
