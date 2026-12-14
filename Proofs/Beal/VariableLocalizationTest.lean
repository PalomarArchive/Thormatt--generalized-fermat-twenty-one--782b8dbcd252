module

public import Proofs.Beal.VariableIntegral
import Mathlib.Tactic

/-! # Localization from a finite residue test

The mixed factors are global units. Therefore every local qth root of
their relative product is integral, before any denominators are cleared.
This connects the finite derivative matrix to detection on the whole
relative unit group.
-/

@[expose] public section
namespace Proofs.Beal.VariableLocalizationTest

open NumberField VariableWitt VariableAmbient VariableOrbit VariableLocalization
open VariableDetection VariableCover
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5500

variable {p q : ℕ} [Fact p.Prime] [hq : Fact q.Prime]
  {E : Type*} [Field E] [NumberField E] {z η : E}
  {L : Type*} [Field L] [Finite L] [CharP L q]

private theorem integral (j : E ≃+* E) (f : E →+* T q L) (x : (𝓞 E)ˣ) :
    IsIntegral (W q L) (f (relative j x : E)) := by
  have hi : ((x⁻¹ : (𝓞 E)ˣ) : E) = (x:E)⁻¹ := by
    change (asUnit E (x⁻¹) : E) = (asUnit E x : E)⁻¹
    rw [map_inv, Units.val_inv_eq_inv_val]
  rw [relative_val, div_eq_mul_inv, ← map_inv₀, ← hi, map_mul]
  have aux (g : E →+* T q L) (u : (𝓞 E)ˣ) : IsIntegral (W q L) (g (u:E)) :=
    IsIntegral.map_of_comp_eq (algebraMap ℤ (W q L)) g (Subsingleton.elim ..)
      u.val.isIntegral_coe
  exact (aux f x).mul (aux (f.comp j.toRingHom) x⁻¹)

theorem root (j : E ≃+* E) (f : E →+* T q L) (x : (𝓞 E)ˣ)
    (h : powerMap q f (relativeClass q j x) = 1) :
    ∃ y : T q L, IsIntegral (W q L) y ∧ f (x:E) = y^q * f (j (x:E)) := by
  change QuotientGroup.mk' (powers q (T q L))
    (Units.map f.toMonoidHom (relative j x)) = 1 at h
  obtain ⟨y,hy⟩ := (QuotientGroup.eq_one_iff _).mp h
  have eq : (y:T q L)^q = f (relative j x : E) := by
    rw [← Units.val_pow_eq_pow_val, show y^q = Units.map f.toMonoidHom (relative j x) from hy]
    rfl
  refine ⟨y, IsIntegral.of_pow hq.out.pos (eq ▸ integral j f x), ?_⟩
  have n : f (j (x:E)) ≠ 0 := by
    rw [map_ne_zero_iff f f.injective, map_ne_zero_iff j j.injective]
    exact (asUnit E x).ne_zero
  rw [eq, relative_val, map_div₀, div_mul_cancel₀ _ n]

variable (hz : IsPrimitiveRoot z p) (hη : IsPrimitiveRoot η q) (cop : q.Coprime p)

private theorem mapped_word {U : Type*} [Field U] (f : E →+* U) (a : Grid p q → ZMod q) :
    f (word (factor hz hη cop) a : E) =
      ∏ i, (1-f z^(i.1.val+1)*f η^(i.2.val+1))^(a i).val := by
  let g := f.toMonoidHom.comp ((Units.coeHom E).comp (asUnit E))
  change g (word _ _) = _
  rw [word, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow]
  change f (factor hz hη cop i : E) ^ _ = _
  rw [factor_val, map_sub, map_mul, map_one, map_pow, map_pow]

variable [Algebra (ZMod q) L] {w : L}

theorem word_test (j : E ≃+* E) (jz : j z = z⁻¹) (jη : j η = η)
    (f : E →+* T q L) (hw : IsPrimitiveRoot w p) (fz : f z = Z q w) (fη : f η = ξ q L)
    (rank : VariableLocalMatrix.FullRank p q w) (a : Grid p q → ZMod q)
    (h : powerMap q f (relativeClass q j (word (factor hz hη cop) a)) = 1) : a = 0 := by
  obtain ⟨y,hy,eq⟩ := root j f _ h
  have neg := mapped_word hz hη cop (f.comp j.toRingHom) a
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, jz, jη,
    map_inv₀, fz, fη, inv_pow] at neg
  rw [mapped_word, neg, fz, fη] at eq
  obtain ⟨t,ht⟩ := VariableIntegral.word_reduces hw a hy eq
  exact VariableLocalMatrix.independent hw cop rank a ht

variable {k : Type*} [Field k] [NumberField k] [Algebra k E] [FiniteDimensional k E]
  [IsCyclotomicExtension {p*q} ℚ E] [Fact (Odd q)] {r : k}

include hz hη cop in
/-- Injectivity on relative unit classes using the finite residue rows. -/
theorem units (hr : IsPrimitiveRoot r q) (odd : Odd p) (deg : Module.finrank k E = 2)
    (j : E ≃+* E) (jz : j z = z⁻¹) (jη : j η = η)
    (fix : ∀ x : k, j (algebraMap k E x) = algebraMap k E x)
    (f : E →+* T q L) (hw : IsPrimitiveRoot w p) (fz : f z = Z q w) (fη : f η = ξ q L)
    (rank : VariableLocalMatrix.FullRank p q w) :
    ∀ u, powerMap q f (relativeClass q j u) = 1 → relativeClass q j u = 1 :=
  unit_detection hz hη cop hr odd deg j jη fix f (word_test hz hη cop j jz jη f hw fz fη rank)

#print axioms root
#print axioms word_test
#print axioms units

end
end Proofs.Beal.VariableLocalizationTest
