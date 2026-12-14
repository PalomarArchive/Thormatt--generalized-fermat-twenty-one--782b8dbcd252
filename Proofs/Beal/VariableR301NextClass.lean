module

public import Proofs.Beal.VariableR301Projection
public import Proofs.Beal.VariableR301SymbolVector
import Mathlib.Tactic

/-! # Uniqueness of the virtual cyclic difference in weights six and eight -/

@[expose] public section
namespace Proofs.Beal.VariableR301NextClass
open NumberField Polynomial VariableCover VariableLocalization
open VariableOrbitUnits (E O generator generator_primitive)
open VariableR301Centered (Good ξ hξ)
open VariableR301LiftAction (poly)
open VariableR301LiftWeights (weight multiplier)
open VariableR301GlobalField (tameGal signGal j σ hj hs)
open VariableR301Admissible (β)
open VariableOrbitSevenVirtual (Away)
open VariableOrbitSymbolAction (act component)
open VariableOrbitProjection (project)
open VariableSplitSection (Extends)
open VariableExclusion (powerClass)
open scoped VariableR301GlobalField
open VariableR301Projection (half above inverse central commute involutive admissible)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

local notation "Base" => E 301

variable {m : ℕ} (hm : Good m)
variable {L : Type} [Field L] [NumberField L]

include hm in
theorem even (S : Gal(L/ℚ)) {c : PowerClasses 43 L}
    (wt : act 43 S.toRingEquiv c = c^weight m) :
    act 43 (S^21).toRingEquiv c = c := by
  have e : weight m ^ 21 ≡ 1 [MOD 43] := by rcases hm with rfl|rfl <;> decide
  rw [VariableR301SymbolInertia.raised S wt,pow_eq_pow_of_modEq e
    (VariableKernel.classes_exponent c),pow_one]

theorem away_div {w v : Lˣ} (hw : Away 7 43 w) (hv : Away 7 43 v) : Away 7 43 (w/v) := by
  intro P p
  rw [Units.val_div_eq_div_val,map_div₀,WithZero.log_div
    ((P.valuation L).ne_zero_iff.mpr w.ne_zero) ((P.valuation L).ne_zero_iff.mpr v.ne_zero)]
  exact dvd_sub (hw P p) (hv P p)

variable [Algebra Base L] [IsSplittingField Base L (poly m)]
variable {τ : Gal(L/Base)} (ne : τ ≠ 1) {S J : Gal(L/ℚ)} (hS : Extends tameGal S)
    (hJ : Extends signGal J)

include hm ne hS hJ

theorem no_fixed {w : Lˣ} (hw : Away 7 43 w)
    (fixed : act 43 τ.toRingEquiv (powerClass 43 w) = powerClass 43 w)
    (neg : act 43 J.toRingEquiv (powerClass 43 w) = (powerClass 43 w)⁻¹)
    (wt : act 43 S.toRingEquiv (powerClass 43 w) = powerClass 43 w ^ weight m) :
    powerClass 43 w = 1 := by
  have gal := VariableR301LiftAction.extension hm L
  let : IsGalois Base L := gal.1
  let : IsCyclic Gal(L/Base) := gal.2.1
  have inv : (S^21).toRingEquiv (algebraMap Base L ξ) = (algebraMap Base L ξ)⁻¹ := by
    rw [above hS,inverse,map_inv₀]
  obtain ⟨y,_,r,wt'⟩ := VariableOrbitProjection.descend
    (h:=half) (j:=j) (s:=σ) (H:=(S^21).toRingEquiv) (S:=S.toRingEquiv) (J:=J.toRingEquiv)
    (VariableR301SymbolVector.generates hm ne) (above hS) (central hm hS)
    (hξ.map_of_injective (algebraMap Base L).injective) inv hS hJ
    involutive (commute tameGal) (commute signGal) fixed (even hm S wt) neg wt
  have good := admissible hm hw r .axis
  have he : weight m = ((3:ZMod 43)^(m-1)).val := by rcases hm with rfl|rfl <;> decide
  rw [he] at wt'
  have mem : m ∈ ({7,9} : Finset ℕ) := by rcases hm with rfl|rfl <;> decide
  have absent := VariableR301Weights.second hj hs .axis good mem wt'
  rw [←r,absent,map_one]

/-- A common cyclic difference, sign and even tame weight determine the
power class for elements virtual away from seven. -/
theorem unique {w v : Lˣ} (hw : Away 7 43 w) (hv : Away 7 43 v)
    (nw : act 43 J.toRingEquiv (powerClass 43 w) = (powerClass 43 w)⁻¹)
    (nv : act 43 J.toRingEquiv (powerClass 43 v) = (powerClass 43 v)⁻¹)
    (tw : act 43 S.toRingEquiv (powerClass 43 w) = powerClass 43 w ^ weight m)
    (tv : act 43 S.toRingEquiv (powerClass 43 v) = powerClass 43 v ^ weight m)
    (same : act 43 τ.toRingEquiv (powerClass 43 w) / powerClass 43 w =
      act 43 τ.toRingEquiv (powerClass 43 v) / powerClass 43 v) :
    powerClass 43 w = powerClass 43 v := by
  apply div_eq_one.mp
  rw [←_root_.map_div (powerClass 43) w v]
  apply no_fixed hm ne hS hJ (away_div hw hv)
  · rw [_root_.map_div (powerClass 43) w v,_root_.map_div (act 43 τ.toRingEquiv)]
    apply div_eq_one.mp
    rw [div_div_div_comm,same,div_self']
  · rw [_root_.map_div (powerClass 43) w v,_root_.map_div (act 43 J.toRingEquiv),nw,nv,
      inv_div,inv_div_inv (powerClass 43 w) (powerClass 43 v)]
  · rw [_root_.map_div (powerClass 43) w v,_root_.map_div (act 43 S.toRingEquiv),tw,tv,div_pow]

#print axioms even
#print axioms no_fixed
#print axioms unique

end
end Proofs.Beal.VariableR301NextClass
