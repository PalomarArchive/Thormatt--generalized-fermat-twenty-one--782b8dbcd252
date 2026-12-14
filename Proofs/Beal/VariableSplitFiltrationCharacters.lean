module

public import Proofs.Beal.VariableSplitFiltrationFirst
public import Proofs.Beal.VariableSplitFiltrationClosed
import Mathlib.Tactic

/-! # Applying the explicit coordinates to the corrected symbol

For the canonical torsion character the only jet obligations left
are the doubled-precision logarithmic and base formulas. The higher
precision valuation need only be compatible on the ground field.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationCharacters
open Polynomial VariableSplitSymbolProduct VariableSplitSymbolCorrected
  VariableSplitSymbolTorsionLift VariableSplitFiltrationInertia
  VariableSplitFiltrationTop VariableSplitFiltrationLift
  VariableSplitFiltrationLog VariableSplitFiltrationCancel
  VariableSplitFiltrationClosed VariableSplitFiltrationCoordinates
  VariableSplitFiltrationFirst
noncomputable section
set_option maxHeartbeats 1200000

variable {p l : ℕ} [Fact p.Prime] {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
  {P : Place K p} {u : VariableSplitSymbolCorrected.Inputs p K Ω}
  {v : AddValuation Ω (WithTop ℚ)} {x : K}

theorem torsion (ram : P.π^(p-1)= -(p:K)) (large : 3<p)
    (compat : ∀ x, v (algebraMap K Ω x)=WithTop.map (fun n : ℤ => (n:ℚ)) (P.v x))
    (h : Close v (algebraMap K Ω x)) : R P x=0 := by
  apply VariableSplitFiltrationFirst.close ram large
  rw [Close,←map_one (algebraMap K Ω),←map_sub,compat] at h
  unfold Near
  cases e : P.v (x-1) with
  | top => exact le_top
  | coe k =>
    rw [e,WithTop.map_coe] at h
    norm_cast at h
    rw [←WithTop.coe_natCast,WithTop.coe_le_coe]
    omega

theorem normalized (ram : P.π^(p-1)= -(p:K)) (large : 3<p)
    (compat : ∀ x, v (algebraMap K Ω x)=WithTop.map (fun n : ℤ => (n:ℚ)) (P.v x))
    (delta : 2≤v (algebraMap K Ω x-1-algebraMap K Ω P.π)) : R P x=1 := by
  rw [←map_one (algebraMap K Ω),←map_sub,←map_sub] at delta
  apply VariableSplitFiltrationFirst.normal ram large
  apply depth (w:=v.comap (algebraMap K Ω)) compat
  change ((2:ℕ):WithTop ℚ)≤v _
  simpa using delta

/-- A version of the deep hypotheses using only the two remaining
higher-precision evaluations on an arbitrary representative. -/
def Higher (P : Place K p) (u : VariableSplitSymbolCorrected.Inputs p K Ω) (l : ℕ) : Prop :=
  ∀ (i : ℕ), 0 < i → ∀ a : K, UnitAt P a →
    ∀ U : (ZMod p)[X], U.coeff 0=1 → reduce P a=image p (C (P.r a)*U) →
    let x := P.π^(p+i)*a
    let Y := C (P.r a)*X^i*U
    u.L (1-x)=up (Y.coeff (l-1)) ∧
      ∃ j : ZMod p, u.D x=up j ∧ 2*j=twice_base (logarithm U) Y i l

theorem jets (b : Local P u v l) (res : b.res.r=reduce P)
    (r : u.R=R P) (j : Higher P u l) : Jets b := by
  intro i hi a ha
  obtain ⟨U,hU,e⟩ := VariableSplitFiltrationUnit.represent b.ram ha
  obtain ⟨c,k,hk,h⟩ := j i hi a ha U hU e
  refine ⟨P.r a,U,k,hU,?_,?_,c,hk,h⟩
  · rw [res]
    exact VariableSplitFiltrationUnit.deep b.ram ha e i
  · rw [r]
    exact VariableSplitFiltrationFirst.deep b.large ha e hU i

#print axioms normalized
#print axioms torsion
#print axioms jets
end
end Proofs.Beal.VariableSplitFiltrationCharacters
