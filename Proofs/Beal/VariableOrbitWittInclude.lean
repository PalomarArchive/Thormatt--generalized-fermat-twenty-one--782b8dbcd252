module

public import Proofs.Beal.VariableOrbitWittAction
import Mathlib.Tactic

/-! # Functorial maps on unramified and cyclotomic fields -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitWittInclude
open Polynomial VariableWitt VariableAmbient
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable (q : ℕ) [Fact q.Prime]
variable {K L : Type*} [Field K] [Field L] [Finite K] [Finite L] [CharP K q] [CharP L q]

variable (i : K →+* L)
def frac : U q K →+* U q L :=
  IsFractionRing.map (WittVector.map_injective (p:=q) i i.injective)

def ext : T q K →+* T q L :=
  AdjoinRoot.map (frac q i) (phi q K) (phi q L) (by rw [map_cyclotomic])

omit [Finite K] [Finite L] [CharP K q] in
theorem frac_algebra (x : W q K) :
    frac q i (algebraMap (W q K) (U q K) x) =
      algebraMap (W q L) (U q L) (WittVector.map i x) := by
  unfold frac IsFractionRing.map
  rw [IsLocalization.map_eq]

theorem base (x : U q K) :
    ext q i (AdjoinRoot.of (phi q K) x) = AdjoinRoot.of (phi q L) (frac q i x) :=
  AdjoinRoot.map_of _ _ _ _ _

theorem root : ext q i (ξ q K) = ξ q L := AdjoinRoot.map_root _ _ _ _

theorem integer (x : W q K) :
    ext q i (incl q K x) = incl q L (WittVector.map i x) := by
  rw [incl,RingHom.comp_apply,base,frac_algebra]
  rfl

theorem teich (w : K) :
    ext q i (Z q w) = Z q (i w) := by
  rw [Z,integer,liftRoot,WittVector.map_teichmuller]
  rfl

theorem compose (j : L →+* K) (e : ∀ x, j (i x) = x) (a : T q K) :
    ext q j (ext q i a) = a := by
  have f : (frac q j).comp (frac q i) = RingHom.id (U q K) := by
    apply IsFractionRing.ringHom_ext (A:=W q K)
    intro x
    rw [RingHom.comp_apply,frac_algebra,frac_algebra,RingHom.id_apply]
    congr 1
    ext n
    rw [WittVector.map_coeff,WittVector.map_coeff,e]
  have h : (ext q j).comp (ext q i) = RingHom.id (T q K) := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply,base,RingHom.id_apply]
      exact congrArg (AdjoinRoot.of (phi q K)) (DFunLike.congr_fun f x)
    · change ext q j (ext q i (ξ q K))=ξ q K
      rw [root,root]
  exact DFunLike.congr_fun h a

def action (j : L ≃+* L) : T q L ≃+* T q L :=
  { ext q j.toRingHom with
    invFun := ext q j.symm.toRingHom
    left_inv := compose q j.toRingHom j.symm.toRingHom j.symm_apply_apply
    right_inv := compose q j.symm.toRingHom j.toRingHom j.apply_symm_apply }

open VariableOrbitWittAction (power power_base power_root)

theorem natural {K L : Type} [Field K] [Field L] [Finite K] [Finite L] [CharP K q] [CharP L q]
    (i : K →+* L) (a : ℕ) (ha : a.Coprime q) (y : T q K) :
    ext q i (power q K a ha y) = power q L a ha (ext q i y) := by
  have eq : (ext q i).comp (power q K a ha) = (power q L a ha).comp (ext q i) := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply,power_base,base]
    · change ext q i (power q K a ha (ξ q K)) = power q L a ha (ext q i (ξ q K))
      rw [power_root,map_pow,root,power_root]
  exact DFunLike.congr_fun eq y

#print axioms natural
#print axioms base
#print axioms root
#print axioms teich
#print axioms action

end
end Proofs.Beal.VariableOrbitWittInclude
