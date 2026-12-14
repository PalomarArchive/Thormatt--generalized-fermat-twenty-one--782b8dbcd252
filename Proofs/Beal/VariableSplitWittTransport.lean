module

public import Proofs.Beal.VariableSplitWittEquiv
public import Proofs.Beal.VariableSplitWittTame
import Mathlib.Tactic

/-! # Transport of the chosen tame generator to the Witt model -/

@[expose] public section
namespace Proofs.Beal.VariableSplitWittTransport
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceTame
open VariableSplitPlaceAction VariableSplitComplement VariableSplitWittEquiv
open VariableAmbient hiding incl
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : CharZero K := charZero_of_injective_ringHom ι.injective

local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

theorem tame (s : T 29 F →+* T 29 F)
    (hof : ∀ y : U 29 F, s (AdjoinRoot.of (phi 29 F) y) = AdjoinRoot.of (phi 29 F) y)
    (hξ : s (ξ 29 F) = ξ 29 F ^ 2) (x : K) : equiv (σ x) = s (equiv x) := by
  have h : σ.toRingHom.comp down = down.comp s := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro a
      change σ (down (AdjoinRoot.of (phi 29 F) a)) = down (s (AdjoinRoot.of (phi 29 F) a))
      rw [hof,down_of]
      exact VariableSplitWittPadic.fixed (VariableSplitWittScalar.coeff a)
    · change σ (down (ξ 29 F)) = down (s (ξ 29 F))
      rw [hξ,map_pow,down_ξ,χ,action,delta_twentynine E VariableR203Kernel.hξ.pow_eq_one,map_pow]
  apply down.injective
  rw [down_equiv]
  have e : σ (down (equiv x)) = down (s (equiv x)) := DFunLike.congr_fun h (equiv x)
  rwa [down_equiv] at e

theorem compat (x : K) : equiv (σ x) = VariableSplitWittTame.tame F (equiv x) :=
  tame (VariableSplitWittTame.tame F).toRingHom VariableSplitWittTame.base
    (VariableSplitWittTame.root F) x

variable {L : Type*} [Field L] [Finite L] [CharP L 29] (i : F →+* L)

theorem compat_ext (x : K) :
    VariableSplitWittInclude.ext i (equiv (σ x)) =
      VariableSplitWittTame.tame L (VariableSplitWittInclude.ext i (equiv x)) := by
  rw [compat,VariableSplitWittTame.natural]

theorem ext_χ : VariableSplitWittInclude.ext i (equiv χ) = ξ 29 L := by
  rw [equiv_χ,VariableSplitWittInclude.root]

theorem ext_w : VariableSplitWittInclude.ext i (equiv w) = Z 29 (7:L) := by
  rw [equiv_w,VariableSplitWittInclude.teich,map_ofNat]

#print axioms tame
#print axioms compat
#print axioms compat_ext
#print axioms ext_χ
#print axioms ext_w

end
end Proofs.Beal.VariableSplitWittTransport
