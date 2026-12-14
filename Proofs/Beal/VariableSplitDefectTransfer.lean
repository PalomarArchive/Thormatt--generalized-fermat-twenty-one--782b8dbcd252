module

public import Proofs.Beal.VariableSplitDefectInflate
public import Proofs.Beal.VariableSplitNextClass
import Mathlib.Tactic

/-! # Transfer from the exceptional first obstruction to two local divisions

The global hypothesis is that a nontrivial signed class is killed by
restriction to the centered radical. The local hypotheses are ordinary
two-step divisions of the original class at two prescribed embeddings.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitDefectTransfer
open Polynomial NumberField VariableCover VariableLocalization VariableSplitInflation
  VariableSplitUnitAction VariableSplitSection VariableR203OrbitUnits VariableR203Kernel
  VariableSplitKummer VariableSplitCentered VariableSplitUnitFinal VariableSplitUnitBranches
  VariableSplitDefectLocal VariableSplitPreimageDefect VariableCusp
noncomputable section
set_option maxHeartbeats 635000
set_option maxRecDepth 8000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Odd 29) := ⟨by decide⟩
local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

variable {L : Type} [Field L] [NumberField L] [Algebra E L]
    [IsSplittingField E L (radical 29 (centered hz hξ : O))]
    {u : Δ →* Gal(L/ℚ)} {R : Gal(L/ℚ)} {τ : Gal(L/E)}
    (ext : ∀ d, Extends (b d) (u d))
local notation "i" => algebraMap E L

omit [NumberField L] in
theorem descent (nt : τ ≠ 1) (z : L) (hz' : τ z=z) : ∃ y : E, i y=z := by
  let : IsGalois E L := (VariableSplitKummer.extension hz hξ L).1
  apply IntermediateField.mem_bot.mp
  apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
  intro a
  have fix : τ ∈ MulAction.stabilizer Gal(L/E) z := hz'
  exact Subgroup.zpowers_le.mpr fix (VariableSplitNextClass.generates nt a)

omit [Algebra E L] [NumberField L] [IsSplittingField E L (radical 29 (centered hz hξ : O))] in
theorem beta_ne (br : Branch) : β br ≠ 0 := by
  intro h
  have nz : ((2*β br)⁻¹)^2 ≠ 0 := Units.ne_zero (η br)
  exact nz (by rw [h];norm_num)

variable {k M : Type*} [Field k] [Field M] [CharZero M]
    [Algebra k E] [Algebra k L] [IsScalarTower k E L]
    {d : k} [Fact (Irreducible (branchPoly d))]
    [IsDedekindDomain (Cover 29 d)] [IsDedekindDomain (Cover 29 (algebraMap k L d))]
    {f : L →+* M} {σ : M ≃+* M}
    (comm : Function.Commute (u s).toRingEquiv R.toRingEquiv)
    (compat : ∀ y, f (u s y) = σ (f y))
    (blocked : Blocked u R τ f) (nt : τ ≠ 1)
    (fix : ∀ y : k, b jIndex (algebraMap k E y)=algebraMap k E y)
    (br : Branch) (hb : (β br)^2=algebraMap k E d)

local notation "j" => algebraMap k L
local notation "g" => f.comp R.toRingEquiv.toRingHom
local notation "hr" => IsPrimitiveRoot.map_of_injective hξ (RingHom.injective (i))
local notation "J" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (u jIndex))

include ext comm compat blocked nt fix in
theorem excluded {e e' : M} [IsDedekindDomain (Cover 29 e)] [IsDedekindDomain (Cover 29 e')]
    (fe : f (j d)=e) (ge : g (j d)=e') (P : ClassGroup (Cover 29 d))
    (nz : signedCharacter 29 (β br) hb P ≠ 1)
    (dies : powerMap 29 i (signedCharacter 29 (β br) hb P)=1)
    (one : DoubleAt f fe (i ξ) hr (classMap 29 j (d:=d) rfl P))
    (fourth : DoubleAt g ge (i ξ) hr (classMap 29 j (d:=d) rfl P)) : False := by
  have v : (extUnit E L (η br):L) = ((2*i (β br))⁻¹)^2 := by
    change i (((2*β br)⁻¹)^2)=_
    rw [map_pow,map_inv₀,map_mul,map_ofNat]
  obtain ⟨Q,pre,n,hn,_,rel⟩ := defect hb τ.toRingEquiv.toRingHom τ.commutes (beta_ne br)
    (i ξ) hr (τ.commutes ξ) (descent nt) (extUnit E L (η br)) v P nz dies
  have base : RingHom.comp J j=j := by
    ext x
    change u jIndex (j x)=j x
    rw [IsScalarTower.algebraMap_apply k E L,ext jIndex _,fix]
  have jd : J (j d)=j d := DFunLike.congr_fun base d
  have na : i (β br) ≠ 0 := (_root_.map_ne_zero i).mpr (beta_ne br)
  have ha : (i (β br))^2=j d := square hb L
  refine VariableSplitDefectBlocked.excluded ext comm compat blocked br ha na hr Q jd ?_ hn rel ?_ ?_
  · rw [pre]
    exact VariableSplitCoverAction.class_fixed 29 j rfl jd base P
  · exact line f fe ha na (i ξ) hr _ v Q _ pre one
  · exact line g ge ha na (i ξ) hr _ v Q _ pre fourth

#print axioms descent
#print axioms excluded
end
end Proofs.Beal.VariableSplitDefectTransfer
