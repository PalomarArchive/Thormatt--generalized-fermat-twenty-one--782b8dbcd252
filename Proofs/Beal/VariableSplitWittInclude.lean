module

public import Proofs.Beal.VariableAmbient
import Mathlib.Tactic

/-! # Functorial maps on unramified and cyclotomic fields -/

@[expose] public section
namespace Proofs.Beal.VariableSplitWittInclude
open Polynomial VariableWitt VariableAmbient
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
variable {K L : Type*} [Field K] [Field L] [Finite K] [Finite L] [CharP K 29] [CharP L 29]

variable (i : K →+* L)
def frac : U 29 K →+* U 29 L :=
  IsFractionRing.map (WittVector.map_injective (p:=29) i i.injective)

def ext : T 29 K →+* T 29 L :=
  AdjoinRoot.map (frac i) (phi 29 K) (phi 29 L) (by rw [map_cyclotomic])

omit [Finite K] [Finite L] [CharP K 29] in
theorem frac_algebra (x : W 29 K) :
    frac i (algebraMap (W 29 K) (U 29 K) x) =
      algebraMap (W 29 L) (U 29 L) (WittVector.map i x) := by
  unfold frac IsFractionRing.map
  rw [IsLocalization.map_eq]

theorem base (x : U 29 K) :
    ext i (AdjoinRoot.of (phi 29 K) x) = AdjoinRoot.of (phi 29 L) (frac i x) :=
  AdjoinRoot.map_of _ _ _ _ _

theorem root : ext i (ξ 29 K) = ξ 29 L := AdjoinRoot.map_root _ _ _ _

theorem integer (x : W 29 K) :
    ext i (incl 29 K x) = incl 29 L (WittVector.map i x) := by
  rw [incl,RingHom.comp_apply,base,frac_algebra]
  rfl

theorem teich (w : K) :
    ext i (Z 29 w) = Z 29 (i w) := by
  rw [Z,integer,liftRoot,WittVector.map_teichmuller]
  rfl

theorem compose (j : L →+* K) (e : ∀ x, j (i x) = x) (a : T 29 K) :
    ext j (ext i a) = a := by
  have f : (frac j).comp (frac i) = RingHom.id (U 29 K) := by
    apply IsFractionRing.ringHom_ext (A:=W 29 K)
    intro x
    rw [RingHom.comp_apply,frac_algebra,frac_algebra,RingHom.id_apply]
    congr 1
    ext n
    rw [WittVector.map_coeff,WittVector.map_coeff,e]
  have h : (ext j).comp (ext i) = RingHom.id (T 29 K) := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply,base,RingHom.id_apply]
      exact congrArg (AdjoinRoot.of (phi 29 K)) (DFunLike.congr_fun f x)
    · change ext j (ext i (ξ 29 K))=ξ 29 K
      rw [root,root]
  exact DFunLike.congr_fun h a

def action (j : L ≃+* L) : T 29 L ≃+* T 29 L :=
  { ext j.toRingHom with
    invFun := ext j.symm.toRingHom
    left_inv := compose j.toRingHom j.symm.toRingHom j.symm_apply_apply
    right_inv := compose j.symm.toRingHom j.toRingHom j.apply_symm_apply }

#print axioms base
#print axioms root
#print axioms teich
#print axioms action

end
end Proofs.Beal.VariableSplitWittInclude
