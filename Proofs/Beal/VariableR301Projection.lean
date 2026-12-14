module

public import Proofs.Beal.VariableOrbitProjection
public import Proofs.Beal.VariableR301PlaceEmbedding
public import Proofs.Beal.VariableSplitUnramified
public import Proofs.Beal.VariableR301Weights
import Mathlib.Tactic

/-! # Root inversion and projected virtuality on the two radical fields -/

@[expose] public section
namespace Proofs.Beal.VariableR301Projection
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
open scoped VariableR301GlobalField VariableOrbitUnits
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 6000

local notation "Base" => E 301

abbrev half : Base ≃+* Base := (tameGal^21).toRingEquiv

theorem involutive : Function.Involutive half := by
  intro x
  change (tameGal^21) ((tameGal^21) x) = x
  rw [←AlgEquiv.mul_apply,←sq,←pow_mul,show 21*2=42 by rfl,
    VariableR301PlaceAction.tame_pow,AlgEquiv.one_apply]

theorem commute (d : Gal(Base/ℚ)) : Function.Commute half d.toRingEquiv := by
  have eq : (tameGal^21)*d = d*(tameGal^21) := by
    apply (IsCyclotomicExtension.Rat.galEquivZMod 301 Base).injective
    rw [map_mul,map_mul,mul_comm]
  intro x
  change (tameGal^21) (d x) = d ((tameGal^21) x)
  rw [←AlgEquiv.mul_apply,←AlgEquiv.mul_apply,eq]

theorem inverse : half ξ = ξ⁻¹ := by
  have e : (tameGal^21) (generator 301) = generator 301 ^ 85 := by
    rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq 301 Base _
      (generator_primitive 301).pow_eq_one,map_pow,VariableR301GlobalField.tameGal,
      MulEquiv.apply_symm_apply]
    exact congrArg (fun n : ℕ => generator 301 ^ n)
      (by decide : ((⟨218,29,by decide,by decide⟩ : (ZMod 301)ˣ)^21).val.val = 85)
  apply eq_inv_of_mul_eq_one_left
  change (tameGal^21) (generator 301 ^ 7) * generator 301 ^ 7 = 1
  rw [map_pow,e,←pow_mul,←pow_add]
  exact ((generator_primitive 301).pow_eq_one_iff_dvd _).mpr (by decide)

theorem inverted (y : Baseˣ) :
    j (project 43 j y : Base) = (project 43 j y : Base)⁻¹ := by
  rw [project,Units.val_pow_eq_pow_val,Units.val_div_eq_div_val]
  change j (((y:Base)/j (y:Base))^22) = (((y:Base)/j (y:Base))^22)⁻¹
  rw [map_pow,map_div₀,VariableR301Admissible.involutive hj,←inv_pow,inv_div]

variable {m : ℕ} (hm : Good m)
variable {L : Type} [Field L] [NumberField L] [Algebra Base L]
    [IsSplittingField Base L (poly m)]

variable {S : Gal(L/ℚ)} (hS : Extends tameGal S)

include hS in
omit [IsSplittingField Base L (poly m)] in
theorem above (x : Base) :
    (S^21).toRingEquiv (algebraMap Base L x) = algebraMap Base L (half x) := by
  suffices ∀ n : ℕ, (S^n) (algebraMap Base L x) = algebraMap Base L ((tameGal^n) x) from this 21
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',AlgEquiv.mul_apply,AlgEquiv.mul_apply,ih,hS _]

include hm hS in
theorem central (g : Gal(L/Base)) (x : L) :
    (S^21).toRingEquiv (g x) = g ((S^21).toRingEquiv x) := by
  have hc (n : ℕ) : (S^n) (g x) = (g^(multiplier m^n)) ((S^n) x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' S,AlgEquiv.mul_apply,AlgEquiv.mul_apply,ih,
        VariableR301LiftWeights.conjugate hm L hS,←pow_mul,pow_succ]
  have hp : g^43 = 1 := by rw [←VariableR301LiftAction.card hm L]; exact pow_card_eq_one'
  have he : multiplier m^21 ≡ 1 [MOD 43] := by rcases hm with rfl|rfl <;> decide
  change (S^21) (g x) = g ((S^21) x)
  rw [hc 21,pow_eq_pow_of_modEq he hp,pow_one]

include hm in
theorem admissible {w : Lˣ} (hw : Away 7 43 w) {y : Baseˣ}
    (r : powerMap 43 (algebraMap Base L) (powerClass 43 (project 43 j y)) = powerClass 43 w)
    (br : VariableCusp.Branch) :
    VariableSplitTameCriterion.Admissible 43 (β br) j.toRingHom
      (powerClass 43 (project 43 j y)) := by
  have unram : ∀ P : Ideal (𝓞 L), P.IsPrime → P.ramificationIdx (O 301) = 1 :=
    fun P _ => VariableSplitUnramified.unramified (VariableR301PlaceEmbedding.exceptional hm) L P
  have good := VariableOrbitSevenVirtual.descend unram hw r
  have inv := inverted y
  constructor
  · refine ⟨project 43 j y,rfl,?_⟩
    intro v _
    by_cases hv : (7:𝓞 Base) ∈ v.asIdeal
    · rw [VariableExceptional.exceptional_order (p:=7) j hξ
        (VariableR301Admissible.fix hj) inv v hv]
      exact dvd_zero _
    exact good v hv
  · rw [←map_inv]
    exact congrArg (powerClass 43) (Units.ext (inv.trans (Units.val_inv_eq_inv_val _).symm))

#print axioms involutive
#print axioms inverse
#print axioms above
#print axioms central
#print axioms admissible

end
end Proofs.Beal.VariableR301Projection
