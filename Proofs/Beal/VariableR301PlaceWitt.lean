module

public import Proofs.Beal.VariableR301PlaceEquiv
public import Proofs.Beal.VariableOrbitWittInclude
import Mathlib.Tactic

/-! # Compatible embeddings from the completion at four into each Witt field -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceWitt
open VariableR301PlacePrime VariableR301PlaceEquiv VariableR301PlaceAction
open VariableAmbient hiding incl
open VariableR301WittPlaces (tame four)
open VariableR301GlobalField (h)
open VariableOrbitUnits (E)
open VariableAwayAssembly (f f_z f_xi)
open scoped VariableR301GlobalField VariableOrbitUnits
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

theorem tame_equiv (x : K) : equiv (σ x) = tame F (equiv x) := by
  have e : σ.toRingHom.comp down = down.comp (tame F).toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro a
      change σ (down (AdjoinRoot.of (phi 43 F) a)) = down (tame F (AdjoinRoot.of (phi 43 F) a))
      rw [VariableR301WittPlaces.base,down_of]
      exact VariableR301PlacePadic.fixed (VariableR301PlaceScalar.coeff a)
    · change σ (down (ξ 43 F)) = down (tame F (ξ 43 F))
      rw [VariableR301WittPlaces.root,map_pow,down_ξ,χ,action]
      exact (congrArg ι VariableR301GlobalField.tame_ξ).trans (map_pow _ _ _)
  apply down.injective
  rw [down_equiv]
  have e' : σ (down (equiv x)) = down (tame F (equiv x)) := DFunLike.congr_fun e (equiv x)
  rwa [down_equiv] at e'

variable (M : Type) [Field M] [Finite M] [CharP M 43]
abbrev i : F →+* M := ZMod.castHom (dvd_refl 43) M
def g : K →+* T 43 M := (VariableOrbitWittInclude.ext 43 (i M)).comp equiv.toRingHom

theorem compat (x : K) : g M (σ x) = tame M (g M x) := by
  change VariableOrbitWittInclude.ext 43 (i M) (equiv (σ x)) = _
  rw [tame_equiv]
  exact VariableOrbitWittInclude.natural 43 (i M) 3 (by decide) (equiv x)

theorem g_χ : g M χ = ξ 43 M := by
  change VariableOrbitWittInclude.ext 43 (i M) (equiv χ) = _
  rw [equiv_χ,VariableOrbitWittInclude.root]

theorem g_w : g M w = Z 43 (4:M) := by
  change VariableOrbitWittInclude.ext 43 (i M) (equiv w) = _
  rw [equiv_w,VariableOrbitWittInclude.teich,map_ofNat]

theorem first (x : E 301) : g M (ι x) = f (E 301) h (four M) x := by
  have e : (g M).comp ι = f (E 301) h (four M) := by
    apply VariableOrbitWittAction.hom_ext h
    · rw [f_z]
      exact g_w M
    · rw [f_xi]
      exact g_χ M
  exact DFunLike.congr_fun e x

theorem rotated (n : ℕ) (hn : n.Coprime 7) (R : E 301 →+* E 301)
    (Rz : R VariableR301Admissible.z = VariableR301Admissible.z^n)
    (Rt : R VariableR301Admissible.ξ = VariableR301Admissible.ξ)
    (x : E 301) : g M (ι (R x)) = f (E 301) h ((four M).pow_of_coprime n hn) x := by
  have e : ((g M).comp ι).comp R = f (E 301) h ((four M).pow_of_coprime n hn) := by
    apply VariableOrbitWittAction.hom_ext h
    · rw [f_z]
      change g M (ι (R VariableR301Admissible.z)) = _
      rw [Rz,map_pow,map_pow,show g M (ι _) = _ from g_w M,Z,Z,
        VariableWitt.liftRoot_pow,map_pow]
    · rw [f_xi]
      change g M (ι (R VariableR301Admissible.ξ)) = _
      rw [Rt]
      exact g_χ M
  exact DFunLike.congr_fun e x

#print axioms compat
#print axioms first
#print axioms rotated
end
end Proofs.Beal.VariableR301PlaceWitt
