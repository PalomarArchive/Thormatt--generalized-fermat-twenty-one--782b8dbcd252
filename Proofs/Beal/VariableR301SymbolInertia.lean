module

public import Proofs.Beal.VariableSplitSymbolInertia
public import Proofs.Beal.VariableOrbitSymbolAction
import Mathlib.Tactic

/-! # Cyclic invariance of a valuation vector modulo 43

Pulling back a normalized valuation keeps the residue characteristic.
A multiple-of-43 order for the first cyclic difference thus gives the
same condition for every positive power of the generator.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301SymbolInertia

open IsDedekindDomain NumberField VariableOrbitSymbolAction VariableSplitSymbolInertia
open VariableExclusion (powerClass)
open scoped Pointwise
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

variable {L : Type*} [Field L] [NumberField L]

variable {K : Type*} [Field K] [Algebra K L]
variable {w : Lˣ} {p : ℕ}

theorem iterate (τ : Gal(L/K))
    (hd : ∀ v : HeightOneSpectrum (𝓞 L), (p:𝓞 L) ∈ v.asIdeal →
      (43:ℤ) ∣ WithZero.log (v.valuation L (τ (w:L)/(w:L))))
    (v : HeightOneSpectrum (𝓞 L)) (hv : (p:𝓞 L) ∈ v.asIdeal) (n : ℕ) :
    (43:ℤ) ∣ WithZero.log (v.valuation L ((τ^n) (w:L))) -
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
    change (43:ℤ) ∣ WithZero.log (v.valuation L ((τ^n) (τ (w:L)))) -
      WithZero.log (v.valuation L ((τ^n) (w:L))) at hu
    have h := dvd_add hu ih
    rw [sub_add_sub_cancel] at h
    exact h

theorem eigen_order (σ : Gal(L/ℚ)) {m : ℕ}
    (wt : act 43 σ.toRingEquiv (powerClass 43 w) = powerClass 43 w ^ m)
    (v : HeightOneSpectrum (𝓞 L)) :
    (43:ℤ) ∣ WithZero.log (v.valuation L (σ (w:L))) -
      (m:ℤ) * WithZero.log (v.valuation L (w:L)) := by
  rw [component,← map_pow,← div_eq_one,← _root_.map_div (powerClass 43) (Units.map σ.toRingEquiv.toMonoidHom w) (w^m),
    VariableDetection.trivial_iff] at wt
  obtain ⟨z,hz⟩ := wt
  rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val] at hz
  change σ (w:L) / (w:L)^m = z^43 at hz
  have h : (43:ℤ) ∣ WithZero.log (v.valuation L (σ (w:L)/(w:L)^m)) := by
    rw [hz,map_pow,WithZero.log_pow,nsmul_eq_mul]
    exact dvd_mul_right _ _
  rw [map_div₀,WithZero.log_div ((v.valuation L).ne_zero_iff.mpr
    ((map_ne_zero_iff σ σ.injective).mpr w.ne_zero))
    ((v.valuation L).ne_zero_iff.mpr (pow_ne_zero _ w.ne_zero)),
    map_pow,WithZero.log_pow,nsmul_eq_mul] at h
  exact h

theorem raised (S : Gal(L/ℚ)) {c : VariableCover.PowerClasses 43 L} {a : ℕ}
    (wt : act 43 S.toRingEquiv c = c^a) (n : ℕ) :
    act 43 (S^n).toRingEquiv c = c^(a^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,pow_one]
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ c
    rfl
  | succ n ih =>
    have eq : act 43 (S^(n+1)).toRingEquiv c =
        act 43 S.toRingEquiv (act 43 (S^n).toRingEquiv c) := by
      rw [pow_succ']
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ c
      rfl
    rw [eq,ih,map_pow,wt,←pow_mul,pow_succ']

#print axioms raised
#print axioms iterate
#print axioms eigen_order
end
end Proofs.Beal.VariableR301SymbolInertia
