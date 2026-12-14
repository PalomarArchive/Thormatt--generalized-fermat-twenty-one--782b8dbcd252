module

public import Proofs.Beal.VariableSplitNextClass
import Mathlib.Tactic

/-! # Cyclic invariance of a valuation vector modulo 29

Pulling back a normalized valuation keeps the residue characteristic.
A multiple-of-29 order for the first cyclic difference thus gives the
same condition for every positive power of the generator.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolInertia

open IsDedekindDomain NumberField VariableSplitInertiaSeven VariableSplitInflation
open VariableExclusion (powerClass)
open scoped Pointwise
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

variable {L : Type*} [Field L] [NumberField L]

theorem pullback (f : L ≃+* L) (v : HeightOneSpectrum (𝓞 L)) :
    ∃ u : HeightOneSpectrum (𝓞 L),
      (∀ x : 𝓞 L, x ∈ u.asIdeal ↔ RingOfIntegers.mapRingEquiv f x ∈ v.asIdeal) ∧
      ∀ x : L, v.valuation L (f x) = u.valuation L x := by
  obtain ⟨u,_,h⟩ := transport f v
  refine ⟨u,fun x => ?_,h⟩
  rw [← u.valuation_lt_one_iff_mem (K:=L),← v.valuation_lt_one_iff_mem (K:=L),← h]
  rfl

theorem motion {K : Type*} [Field K] [Algebra K L] (ρ : Gal(L/K))
    (v u : HeightOneSpectrum (𝓞 L)) (he : ρ • u.asIdeal = v.asIdeal)
    (x : L) : v.valuation L (ρ x) = u.valuation L x := by
  obtain ⟨v',hm,hv⟩ := pullback ρ.toRingEquiv v
  have hh : v' = u := by
    apply HeightOneSpectrum.ext
    ext a
    rw [hm,←he]
    change ρ • a ∈ ρ • u.asIdeal ↔ _
    exact Ideal.smul_mem_pointwise_smul_iff
  exact hh ▸ hv x

variable {K : Type*} [Field K] [Algebra K L]
variable {w : Lˣ} {p : ℕ}

theorem iterate (τ : Gal(L/K))
    (hd : ∀ v : HeightOneSpectrum (𝓞 L), (p:𝓞 L) ∈ v.asIdeal →
      (29:ℤ) ∣ WithZero.log (v.valuation L (τ (w:L)/(w:L))))
    (v : HeightOneSpectrum (𝓞 L)) (hv : (p:𝓞 L) ∈ v.asIdeal) (n : ℕ) :
    (29:ℤ) ∣ WithZero.log (v.valuation L ((τ^n) (w:L))) -
      WithZero.log (v.valuation L (w:L)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨u,hm,he⟩ := pullback (τ^n).toRingEquiv v
    have hu := hd u ((hm _).mpr (by rw [map_natCast]; exact hv))
    rw [←he,map_div₀,map_div₀, WithZero.log_div
      ((v.valuation L).ne_zero_iff.mpr ((map_ne_zero_iff _ (τ^n).toRingEquiv.injective).mpr
        ((map_ne_zero_iff τ τ.injective).mpr w.ne_zero)))
      ((v.valuation L).ne_zero_iff.mpr ((map_ne_zero_iff _ (τ^n).toRingEquiv.injective).mpr
        w.ne_zero))] at hu
    rw [pow_succ,AlgEquiv.mul_apply]
    change (29:ℤ) ∣ WithZero.log (v.valuation L ((τ^n) (τ (w:L)))) -
      WithZero.log (v.valuation L ((τ^n) (w:L))) at hu
    have h := dvd_add hu ih
    rw [sub_add_sub_cancel] at h
    exact h

theorem eigen_order (σ : Gal(L/ℚ)) {m : ℕ}
    (wt : act σ.toRingEquiv (powerClass 29 w) = powerClass 29 w ^ m)
    (v : HeightOneSpectrum (𝓞 L)) :
    (29:ℤ) ∣ WithZero.log (v.valuation L (σ (w:L))) -
      (m:ℤ) * WithZero.log (v.valuation L (w:L)) := by
  rw [component,← map_pow,← div_eq_one,← _root_.map_div (powerClass 29) (Units.map σ.toRingEquiv.toMonoidHom w) (w^m),
    VariableDetection.trivial_iff] at wt
  obtain ⟨z,hz⟩ := wt
  rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val] at hz
  change σ (w:L) / (w:L)^m = z^29 at hz
  have h : (29:ℤ) ∣ WithZero.log (v.valuation L (σ (w:L)/(w:L)^m)) := by
    rw [hz,map_pow,WithZero.log_pow,nsmul_eq_mul]
    exact dvd_mul_right _ _
  rw [map_div₀,WithZero.log_div ((v.valuation L).ne_zero_iff.mpr
    ((map_ne_zero_iff σ σ.injective).mpr w.ne_zero))
    ((v.valuation L).ne_zero_iff.mpr (pow_ne_zero _ w.ne_zero)),
    map_pow,WithZero.log_pow,nsmul_eq_mul] at h
  exact h

#print axioms motion
#print axioms iterate
#print axioms eigen_order
end
end Proofs.Beal.VariableSplitSymbolInertia
