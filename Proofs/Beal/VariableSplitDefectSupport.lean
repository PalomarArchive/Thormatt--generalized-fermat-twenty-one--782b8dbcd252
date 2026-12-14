module

public import Proofs.Beal.VariableSplitDefectAverage
import Mathlib.Tactic

/-! # Compatibility of the projector with signed characters

The image of the signed character is stable under the twisted
operator. Projected classes therefore retain virtuality directly.
Any local restriction on the branch line vanishes after projection.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitDefectSupport
open Polynomial NumberField VariableCover VariableLocalization VariableSplitInflation
  VariableSplitUnitAction VariableSplitSection VariableSplitComplement
  VariableSplitDefectAverage VariableSplitGoodAway VariableSplitVirtualBase
  VariableR203OrbitUnits VariableR203Kernel VariableSplitKummer VariableSplitCentered
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 610000
set_option maxRecDepth 7000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Odd 29) := ⟨by decide⟩
local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

section Abstract
variable {L : Type*} [Field L] (S : L ≃+* L)
  (ord : ∀ x : PowerClasses 29 L, (act S)^[28] x=x)

theorem change_base {K : Type*} [Field K] (f : L →+* K) (σ : K ≃+* K)
    (compat : ∀ y, f (S y) = σ (f y)) (x : PowerClasses 29 L) :
    powerMap 29 f (act S x) = act σ (powerMap 29 f x) := by
  obtain ⟨z,rfl⟩ := onto x
  exact congrArg (powerClass 29)
    (Units.ext (show f (S (z:L)) = σ (f (z:L)) from compat _))

include ord in
theorem local_trivial {K : Type*} [Field K] {f : L →+* K} {σ : K ≃+* K}
    (compat : ∀ y, f (S y) = σ (f y)) {e x : PowerClasses 29 L}
    (fix : act S e=e) (line : ∃ m : ℤ, powerMap 29 f x=powerMap 29 f e ^ m) :
    powerMap 29 f (trace (act S) 28 x)=1 := by
  obtain ⟨m,hm⟩ := line
  have c := change_base S f σ compat
  refine local_zero (D:= PowerClasses 29 K) (act S) (fun v => VariableKernel.classes_exponent v) ord (powerMap 29 f) (act σ) c (x:=x) ?_
  rw [c,hm,map_zpow,←c,fix]

variable [NumberField L] {a d : L} (ha : a^2=d) (na : a ≠ 0)
  [IsDedekindDomain (Cover 29 d)]
local notation "χ" => VariableSplitSigned.signedCharacter 29 ha na

theorem supported (fix : S a=a) (h : Good a) (Q : ClassGroup (Cover 29 d))
    (m : ℤ) {w : Lˣ} (eq : powerClass 29 w = (trace (act S) 28 (χ Q))^m) : Away w := by
  have sd : S.toRingHom d=d := by
    change S d=d
    rw [←ha,map_pow,fix]
  have mem : ∃ P, χ P = trace (act S) 28 (χ Q) := by
    refine stable (act S) (fun x => ∃ P, χ P = x) ⟨1,map_one _⟩ ?_ ?_ _ ⟨Q,rfl⟩
    · rintro x y ⟨P,rfl⟩ ⟨U,rfl⟩
      exact ⟨P*U,map_mul _ P U⟩
    · rintro x ⟨P,rfl⟩
      refine ⟨(classMap 29 S.toRingHom sd P)^9,?_⟩
      rw [map_pow,VariableSplitCoverAction.signed_character_map 29 S.toRingHom sd na na fix ha ha P]
      rfl
  obtain ⟨P,hP⟩ := mem
  exact away ha na h (P^m) (eq.trans (by rw [map_zpow,hP]))

end Abstract

section Concrete
variable {L : Type} [Field L] [NumberField L] [Algebra E L]
    [IsSplittingField E L (radical 29 (centered hz hξ : O))]

omit [NumberField L] [Algebra E L] [IsSplittingField E L (radical 29 (centered hz hξ : O))] in
theorem iterate_act {K : Type*} [Field K] [Algebra K L] (g : Gal(L/K))
    (x : PowerClasses 29 L) (n : ℕ) :
    (act g.toRingEquiv)^[n] x = act (g^n).toRingEquiv x := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply,pow_zero]
    obtain ⟨x,rfl⟩ := onto x
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ']
    obtain ⟨x,rfl⟩ := onto x
    rfl

variable {S : Gal(L/ℚ)} (ext : Extends (b s) S)
include ext

theorem orbit (x : PowerClasses 29 L) : (act S.toRingEquiv)^[28] x=x := by
  rw [b_s] at ext
  have so := VariableSplitComplement.order hz hξ L ext
  rw [iterate_act,←so,pow_orderOf_eq_one]
  obtain ⟨x,rfl⟩ := onto x
  rfl

theorem conjugation (τ : Gal(L/E)) (x : PowerClasses 29 L) :
    act S.toRingEquiv ((act τ.toRingEquiv)^[13] x) =
      act τ.toRingEquiv (act S.toRingEquiv x) := by
  rw [b_s] at ext
  have ord : τ^29=1 := by rw [←(exceptional hz hξ).card L];exact pow_card_eq_one'
  rw [iterate_act]
  obtain ⟨x,rfl⟩ := onto x
  apply congrArg (powerClass 29)
  apply Units.ext
  change S ((τ^13) (x:L)) = τ (S (x:L))
  rw [nine hz hξ L ext (τ^13),←pow_mul,
    pow_eq_pow_of_modEq (by decide : 13*9 ≡ 1 [MOD 29]) ord,pow_one]

end Concrete

#print axioms supported
#print axioms local_trivial
#print axioms orbit
#print axioms conjugation
end
end Proofs.Beal.VariableSplitDefectSupport
