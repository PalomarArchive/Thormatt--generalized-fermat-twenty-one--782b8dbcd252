module

public import Proofs.Beal.VariableSplitDepthProfile
public import Proofs.Beal.VariableSplitGlobalPoint
public import Proofs.Beal.VariableSplitCoverAction
import Mathlib.Tactic

/-! # Two successive local divisions at both places of the centered extension

After the global signed class dies upstairs, its localization is trivial.
At either of the two good shifts this forces an actual double division
of the original global class with the distinguished rotation.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitDepthDouble
open NumberField VariableDescent VariableLocalization VariableRealFactor VariableCusp VariableCover
open VariableSplitGlobalField VariableSplitGlobalCurve VariableSplitGlobalPoint
open VariableSplitDepthProfile VariableSplitWittDisk
open VariableR203OrbitUnits (E)
open VariableAwayAssembly (f)
open scoped VariableAmbient VariableWitt
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8500

variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {7} ℚ B]
    [IsCMField B] {v : B} {hv : IsPrimitiveRoot v 7} {br : Branch}
    {M : Type*} [Field M] [Finite M] [CharP M 29]
    {i : ZMod 29 →+* M} (solves : VariableSplitSamples.Solves 29 i)
    {a b : ℤ} {U U₀ : Option (F B × F B)}

local notation "G" => ClassGroup (Cover 29 (d hv br))

open VariableAmbient (T)
open VariableSplitDepthSeven (prim prim4 shifts)
open VariableSplitUnitAction (ξ)
open VariableR203Kernel (hξ)
open VariableSplitDefectLocal (DoubleAt)

variable {L : Type*} [Field L] [Algebra E L]

local notation "ι" => algebraMap E L
local notation "ι₀" => algebraMap k L
local notation "ξ₀" => IsPrimitiveRoot.map_of_injective hξ (RingHom.injective ι)

section Place

variable {w : ZMod 29} (hw : IsPrimitiveRoot w 7)
    (g : L →+* T 29 M) (comm : ∀ x, g (algebraMap E L x)=f E h (hw.map_of_injective i.injective) x)

local notation "hi" => IsPrimitiveRoot.map_of_injective hw (RingHom.injective i)

include comm in
theorem place (hv : IsPrimitiveRoot v 7) (br : Branch) :
    g (ι₀ (d hv br)) = localCurve 7 29 br (i w) := by
  rw [IsScalarTower.algebraMap_apply k E L,comm]
  exact curve_map E h hv br odd hi

include comm in
theorem vanish (x : PowerClasses 29 E) (dies : powerMap 29 ι x=1) :
    powerMap 29 (f E h hi) x=1 := by
  have eq : powerMap 29 g (powerMap 29 ι x) = powerMap 29 (f E h hi) x := by
    obtain ⟨u,rfl⟩ := VariableSplitInflation.onto x
    exact congrArg (VariableExclusion.powerClass 29)
      (show Units.map g.toMonoidHom (Units.map (ι).toMonoidHom u) =
        Units.map (f E h hi).toMonoidHom u from Units.ext (comm u))
  rw [←eq,dies,map_one]

variable [IsDedekindDomain (Cover 29 (algebraMap k L (d hv br)))]
    [IsDedekindDomain (Cover 29 (localCurve 7 29 br (i w)))]

theorem specialize (P : G) :
    classMap 29 g (place hw g comm hv br) (classMap 29 ι₀ rfl P) =
    classMap 29 (baseMap E h hi) (curve_map E h hv br odd hi) P := by
  have e : g.comp ι₀ = baseMap E h hi := by
    ext x
    change g (ι₀ x)=_
    rw [IsScalarTower.algebraMap_apply k E L,comm]
    rfl
  rw [VariableSplitCoverAction.class_comp]
  generalize_proofs
  simp only [e]

include solves in
theorem double (hs : VariableSplitWitt.Shift h br odd hi)
    (global : Global hv 29 a b br U U₀) (n : ℕ) (P : G)
    (eq : (diff hv br)^[n] P = W global) (gap : n+2 ≤ 28*br.depth 29 a b)
    (dies : powerMap 29 ι (charAt hv br P)=1) :
    DoubleAt g (place hw g comm hv br) (ι ξ) ξ₀ (classMap 29 ι₀ rfl P) := by
  obtain ⟨e,A,root,_⟩ := profile E h hv br odd solves hw global (hb hv br) (beta_eq hv br) n P eq
  have fr : g (ι ξ) = VariableAmbient.ξ 29 M := (comm ξ).trans (VariableAwayAssembly.f_xi E h hi)
  refine VariableSplitDepthWitt.double h br odd hi g _ ξ₀ fr hs _ A gap ?_ ?_
  · rw [specialize hw g comm P]
    exact root
  · rw [specialize hw g comm P]
    exact e.trans (vanish hw g comm _ dies)

end Place

variable [IsDedekindDomain (Cover 29 (algebraMap k L (d hv br)))]
    (g : L →+* T 29 M)

include solves in
theorem first [IsDedekindDomain (Cover 29 (localCurve 7 29 br (i 7)))]
    (comm : ∀ x, g (ι x)=f E h (prim.map_of_injective i.injective) x)
    (global : Global hv 29 a b br U U₀) (n : ℕ) (P : G)
    (eq : (diff hv br)^[n] P = W global) (gap : n+2 ≤ 28*br.depth 29 a b)
    (dies : powerMap 29 ι (charAt hv br P)=1) :
    DoubleAt g (place prim g comm hv br) (ι ξ) ξ₀ (classMap 29 ι₀ rfl P) :=
  double solves prim g comm (shifts h br odd i).1 global n P eq gap dies

include solves in
theorem fourth [IsDedekindDomain (Cover 29 (localCurve 7 29 br (i (7^4))))]
    (comm : ∀ x, g (ι x)=f E h (prim4.map_of_injective i.injective) x)
    (global : Global hv 29 a b br U U₀) (n : ℕ) (P : G)
    (eq : (diff hv br)^[n] P = W global) (gap : n+2 ≤ 28*br.depth 29 a b)
    (dies : powerMap 29 ι (charAt hv br P)=1) :
    DoubleAt g (place prim4 g comm hv br) (ι ξ) ξ₀ (classMap 29 ι₀ rfl P) :=
  double solves prim4 g comm (shifts h br odd i).2 global n P eq gap dies

#print axioms first
#print axioms fourth
end
end Proofs.Beal.VariableSplitDepthDouble
