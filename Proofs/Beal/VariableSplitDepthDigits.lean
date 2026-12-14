module

public import Proofs.Beal.VariableSplitDepthSeven
import Mathlib.Tactic

/-! # Terminal digit tests at the two good residue embeddings

Over the prime field the elimination polynomial reduces to the
product of the shift and the first transported moment. This avoids
evaluating every other moment. The full test then transfers under
any finite residue extension.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitDepthDigits
open VariableCusp VariableWitt VariableCharacter VariableSplitWitt
  VariableSplitDepthSeven VariableSplitSamples VariableResidue
noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 6500

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

def moment₀ (w : F) (br : Branch) : F :=
  let g := ev w (data br).G
  transport g (br.target 14 (2-(w^29+(w^29)⁻¹)) (-g^2)) 0

def first : Branch → F
  | .axis => 7
  | .unramified => 28
  | .ramified => 18

def fourth : Branch → F
  | .axis => 11
  | .unramified => 15
  | .ramified => 20

theorem values (br : Branch) :
    moment₀ 7 br=first br ∧ moment₀ (7^4) br=fourth br := by
  cases br <;> decide +kernel

theorem test {a E : F} {v : ℕ → F}
    (hs : shift 29 E ≠ 0) (h : transport a v 0 ≠ 0) : Test 29 a E v := by
  rw [Test,resultant,ZMod.pow_card,ZMod.pow_card_sub_one_eq_one hs,mul_one,add_sub_cancel_right]
  exact mul_ne_zero hs h

variable (h : VariableAwayFields.Range 7 29) (br : Branch) (odd : Odd 29)

theorem at_root {w : F} (hw : IsPrimitiveRoot w 7) (hs : Shift h br odd hw)
    (hm : moment₀ w br ≠ 0) : TestAt h br odd hw := by
  apply test hs
  have e := (VariableSplitResidue.residues h odd hw (lift br)).1
  have k := (disk h br odd hw).residue
  rw [k,e]
  exact hm

theorem at_first : TestAt h br odd prim := by
  apply at_root h br odd prim (VariableSplitDepthSeven.at_first h br odd)
  rw [(values br).1]
  cases br <;> decide

theorem at_fourth : TestAt h br odd prim4 := by
  apply at_root h br odd prim4 (VariableSplitDepthSeven.at_fourth h br odd)
  rw [(values br).2]
  cases br <;> decide

theorem transfer {w : F} (hw : IsPrimitiveRoot w 7) (ok : TestAt h br odd hw)
    {M : Type*} [Field M] [Finite M] [CharP M 29] (i : F →+* M) :
    TestAt h br odd (hw.map_of_injective i.injective) := by
  have e := Test.map ok i
  have ga : i (ρ 29 F (disk h br odd hw).γ) =
      ρ 29 M (disk h br odd (hw.map_of_injective i.injective)).γ := by
    change ρ 29 M (WittVector.map i (VariableWittDisk.gamma 7 29 br w)) = _
    rw [map_gamma br odd hw i]
    rfl
  rw [ga,map_residue h br odd hw i] at e
  unfold TestAt
  convert e using 1
  ext j
  rw [Function.comp_apply,target i,map_origin br odd hw i,map_sub,map_ofNat,map_add,map_inv₀,map_pow]

#print axioms values
#print axioms at_first
#print axioms at_fourth
#print axioms transfer
end
end Proofs.Beal.VariableSplitDepthDigits
