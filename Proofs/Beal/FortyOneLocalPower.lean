module

public import Proofs.Beal.FortyOneIntegral
public import Proofs.Beal.FortyOneCover
public import Proofs.Beal.FortyOneSamples
import Mathlib.Tactic

/-! # Seventh powers of Witt units in the local conductor field

The norm down the extension of degree six recovers a seventh root in
the unramified field. Integral closure then recovers one in the Witt
ring, where reduction modulo 49 detects the signed sample obstruction.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneLocalPower

open Polynomial
open FortyOneWitt (W R reduce)
open FortyOneIntegral (Unramified Ambient phi z liftRoot)
open FortyOneCover (seventhPowers)
open FortyOneCharacter (Branch)
open FortyOneSamples (Index signed)
noncomputable section

abbrev incl : W →+* Ambient := (AdjoinRoot.of phi).comp (algebraMap W Unramified)
abbrev inclUnits : Wˣ →* Ambientˣ := Units.map incl.toMonoidHom

theorem incl_liftRoot : incl liftRoot = z := rfl
theorem inclUnits_val (u : Wˣ) : (inclUnits u : Ambient) = incl (u:W) := rfl

theorem degree : Module.finrank Unramified Ambient = 6 := by
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (cyclotomic_ne_zero 7 Unramified)),
    AdjoinRoot.powerBasis_dim, natDegree_cyclotomic]
  decide

/-- For a nonzero element a with seventh root w, the element a / N(w)
is a seventh root in the unramified field. -/
theorem seventh_descends {a : Unramified} {w : Ambient}
    (h : w^7 = algebraMap Unramified Ambient a) : ∃ v : Unramified, v^7 = a := by
  have hn := congrArg (Algebra.norm Unramified) h
  rw [map_pow, Algebra.norm_algebraMap, degree] at hn
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  refine ⟨a/Algebra.norm Unramified w, ?_⟩
  rw [div_pow, hn, div_eq_iff (pow_ne_zero _ ha), pow_succ']

/-- No new seventh powers of Witt elements appear in the ambient field. -/
theorem integral_seventh {a : W} {w : Ambient} (h : incl a = w^7) : ∃ v : W, a = v^7 := by
  obtain ⟨v,hv⟩ := seventh_descends (a := algebraMap W Unramified a) h.symm
  have hi : IsIntegral W (v^7) := by rw [hv]; exact isIntegral_algebraMap
  obtain ⟨t,ht⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0 < 7) hi
  refine ⟨t, IsFractionRing.injective W Unramified ?_⟩
  rw [map_pow, ht, hv]

theorem unit_seventh_iff (u : Wˣ) :
    QuotientGroup.mk' (seventhPowers Ambient) (inclUnits u) = 1 ↔
      ∃ v : Wˣ, u = v^7 := by
  refine (QuotientGroup.eq_one_iff _).trans ?_
  constructor
  · rintro ⟨w,hw⟩
    have eq : incl (u:W) = (w:Ambient)^7 := by
      rw [← inclUnits_val, ← Units.val_pow_eq_pow_val, show w^7 = inclUnits u from hw]
    obtain ⟨v,hv⟩ := integral_seventh eq
    have unit : IsUnit v := (isUnit_pow_iff (by decide : 7 ≠ 0)).mp (hv ▸ u.isUnit)
    refine ⟨unit.unit, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, unit.unit_spec, hv]
  · rintro ⟨v,rfl⟩
    exact ⟨inclUnits v, (map_pow inclUnits v 7).symm⟩

theorem unit_detection (u : Wˣ)
    (h : QuotientGroup.mk' (seventhPowers Ambient) (inclUnits u) = 1) :
    ∃ y : R, reduce (u:W) = y^7 := by
  obtain ⟨v,rfl⟩ := (unit_seventh_iff u).mp h
  exact ⟨reduce (v:W), by rw [Units.val_pow_eq_pow_val, map_pow]⟩

/-- The product of any lifts of the signed samples with the obstructed
weights gives a nontrivial class in the full local field. -/
theorem nontrivial (b : Branch) (t : Index → Wˣ)
    (ht : ∀ i, Units.map reduce.toMonoidHom (t i) = signed b i) (n : Index → ℤ)
    (h : ¬ ∃ y : R, ((∏ i, signed b i ^ n i : Rˣ) : R) = y^7) :
    QuotientGroup.mk' (seventhPowers Ambient) (∏ i, inclUnits (t i) ^ n i) ≠ 1 := by
  intro eq
  let u := ∏ i, t i ^ n i
  have hi : inclUnits u = ∏ i, inclUnits (t i) ^ n i := by
    simp only [u, map_prod, map_zpow]
  have hr : Units.map reduce.toMonoidHom u = ∏ i, signed b i ^ n i := by
    simp only [u, map_prod, map_zpow, ht]
  apply h
  rw [← hr]
  exact unit_detection u (hi.symm ▸ eq)

#print axioms seventh_descends
#print axioms unit_seventh_iff
#print axioms unit_detection
#print axioms nontrivial

end
end Proofs.Beal.FortyOneLocalPower
