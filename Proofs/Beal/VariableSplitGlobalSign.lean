module

public import Proofs.Beal.VariableSplitGoodAway
public import Proofs.Beal.VariableSplitLocalization
public import Proofs.Beal.VariableSplitCoverAction
import Mathlib.Tactic

/-! # Sign and valuations of the global character

Extend the constant field until the quadratic branch splits.
Changing the chosen branch to its negative inverts the character.
At good primes the split-cover calculation controls every representative.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitGlobalSign
open VariableCover VariableLocalization VariableSplitVirtualBase
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 5500

local instance : Fact (Odd 29) := ⟨by decide⟩

variable {k E : Type*} [Field k] [Field E] [Algebra k E]
    {d : k} [Fact (Irreducible (branchPoly d))] [IsDedekindDomain (Cover 29 d)]
    [IsDedekindDomain (Cover 29 (algebraMap k E d))]
    (β : E) (hb : β^2=algebraMap k E d) (ne : β ≠ 0)

local notation "i" => algebraMap k E
local notation "χ" => signedCharacter 29 β hb

section
variable [CharZero E]

theorem base (P : ClassGroup (Cover 29 d)) :
    VariableSplitSigned.signedCharacter 29 hb ne (classMap 29 i rfl P) = χ P := by
  rw [VariableSplitLocalization.signed_character_map 29 i rfl (RingHom.id E)
    (RingHom.id_comp _) β hb hb ne rfl]
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (powers 29 E) (χ P)
  rw [←hx]
  rfl

include ne in
theorem inverted (j : E →+* E) (ji : j.comp i = i) (jb : j β = -β)
    (P : ClassGroup (Cover 29 d)) : powerMap 29 j (χ P) = (χ P)⁻¹ := by
  have jd : j (i d) = i d := DFunLike.congr_fun ji d
  have n := neg_ne_zero.mpr ne
  have h := (neg_sq β).trans hb
  rw [←base β hb ne,
    ←VariableSplitCoverAction.signed_character_map 29 j jd ne n jb hb h,
    VariableSplitCoverAction.class_fixed 29 i rfl jd ji,
    VariableSplitCoverAction.signed_neg 29 ne hb]

end

include ne in
theorem away [NumberField E] (good : VariableSplitGoodAway.Good β)
    (P : ClassGroup (Cover 29 d)) {x : Eˣ} (eq : powerClass 29 x = χ P) : Away x :=
  VariableSplitGoodAway.away hb ne good (classMap 29 i rfl P) (eq.trans (base β hb ne P).symm)

#print axioms base
#print axioms inverted
#print axioms away
end
end Proofs.Beal.VariableSplitGlobalSign
