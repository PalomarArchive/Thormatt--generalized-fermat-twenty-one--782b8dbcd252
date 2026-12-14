module

public import Proofs.Beal.VariableOrbitWittAction
public import Proofs.Beal.VariableR301GlobalField
import Mathlib.Tactic

/-! # The six local tests at exponent 43 and conductor 301

The tame generator has exponent 218. Its action fixes the seventh root
and cubes the forty-third root. The six residue choices are powers of four.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301WittPlaces
open VariableR301GlobalField VariableAmbient
open VariableAwayAssembly (f f_z f_xi)
open VariableOrbitUnits (E)
open VariableOrbitInvisible (LocallyTrivial)
open VariableCover VariableLocalization
open scoped VariableOrbitUnits
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8500

variable (M : Type) [Field M] [Finite M] [CharP M 43]

def tame : T 43 M ≃+* T 43 M :=
  VariableOrbitWittAction.lift 43 M 3 29 (by decide) (by decide) (by decide)

theorem base (x : U 43 M) :
    tame M (AdjoinRoot.of (phi 43 M) x) = AdjoinRoot.of (phi 43 M) x :=
  VariableOrbitWittAction.power_base 43 M 3 (by decide) _

theorem fixed (x : VariableWitt.W 43 M) :
    tame M (incl 43 M x) = incl 43 M x := base M _

theorem root : tame M (ξ 43 M) = (ξ 43 M)^3 :=
  VariableOrbitWittAction.power_root 43 M 3 (by decide)

theorem compat {M : Type} [Field M] [Finite M] [CharP M 43]
    {w : M} (hw : IsPrimitiveRoot w 7) (x : E 301) :
    f (E 301) h hw (σ x) = tame M (f (E 301) h hw x) := by
  have he : (f (E 301) h hw).comp σ.toRingHom =
      (tame M).toRingHom.comp (f (E 301) h hw) := by
    apply VariableOrbitWittAction.hom_ext h
    · change f (E 301) h hw (σ (VariableAwayFields.z (E 301) h)) =
        tame M (f (E 301) h hw (VariableAwayFields.z (E 301) h))
      have hz : σ (VariableAwayFields.z (E 301) h) = VariableAwayFields.z (E 301) h := tame_z
      rw [hz, f_z]
      exact (fixed M _).symm
    · change f (E 301) h hw (σ (VariableAwayFields.xi (E 301) h)) =
        tame M (f (E 301) h hw (VariableAwayFields.xi (E 301) h))
      have ht : σ (VariableAwayFields.xi (E 301) h) = (VariableAwayFields.xi (E 301) h)^3 :=
        tame_ξ
      rw [ht, map_pow, f_xi,root]
  exact DFunLike.congr_fun he x

omit [Finite M] in
theorem four : IsPrimitiveRoot (4:M) 7 := by
  have hr : IsPrimitiveRoot (4:ZMod 43) 7 :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))
  simpa only [map_ofNat] using hr.map_of_injective (ZMod.castHom (dvd_refl 43) M).injective

theorem local_trivial {c : PowerClasses 43 (E 301)}
    (kill : ∀ {w : M} (hw : IsPrimitiveRoot w 7), powerMap 43 (f (E 301) h hw) c = 1) :
    LocallyTrivial 43 c :=
  VariableOrbitWittAction.local_trivial h (four M) kill

def residue (i : Fin 6) : M := (4:M)^(i.val+1)

omit [Finite M] in
theorem residue_primitive (i : Fin 6) : IsPrimitiveRoot (residue M i) 7 :=
  (four M).pow_of_coprime (i.val+1)
    ((show ∀ i : Fin 6, (i.val+1).Coprime 7 by decide) i)

omit [Finite M] in
theorem covers {w : M} (hw : IsPrimitiveRoot w 7) :
    ∃ i : Fin 6, residue M i = w := by
  obtain ⟨i,hi,_,he⟩ := (four M).isPrimitiveRoot_iff.mp hw
  have nz : i ≠ 0 := by
    rintro rfl
    exact hw.ne_one (by decide) (he.symm.trans (pow_zero _))
  refine ⟨⟨i-1,by omega⟩,?_⟩
  change (4:M)^(i-1+1) = w
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)]

theorem six {c : PowerClasses 43 (E 301)}
    (kill : ∀ i : Fin 6, powerMap 43 (f (E 301) h (residue_primitive M i)) c = 1) :
    LocallyTrivial 43 c := by
  apply local_trivial M
  intro w hw
  obtain ⟨i,rfl⟩ := covers M hw
  exact kill i

#print axioms compat
#print axioms local_trivial
#print axioms six
end
end Proofs.Beal.VariableR301WittPlaces
