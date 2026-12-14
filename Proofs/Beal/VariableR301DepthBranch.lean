module

public import Proofs.Beal.VariableR301DepthChoice
public import Proofs.Beal.VariableR301GlobalPoint
import Mathlib.Tactic

/-! # Local signed branch data at the six places over 43 -/

@[expose] public section
namespace Proofs.Beal.VariableR301DepthBranch
open NumberField VariableCover VariableCusp VariableRealFactor VariableLocalization
open VariableR301GlobalField VariableR301GlobalCurve VariableR301DepthChoice
open VariableR301Admissible (β)
open VariableOrbitUnits (E)
open VariableAmbient (T)
open scoped VariableAmbient VariableWitt
open VariableSplitWittDisk (localCurve localBeta localSquare localNe curve_map)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {M : Type} [Field M] [Finite M] [CharP M 43] (i : ZMod 43 →+* M)
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {7} ℚ B]
    [IsCMField B] {v : B} (hv : IsPrimitiveRoot v 7) (br : Branch)

abbrev curve (a : I) := localCurve 7 43 br (i (w a))
abbrev ordinate (a : I) := localBeta h br odd (primitive i a)

theorem sq (a : I) : ordinate i br a ^ 2 = curve i br a :=
  localSquare h br odd (primitive i a)
theorem nz (a : I) : ordinate i br a ≠ 0 :=
  localNe h br odd (primitive i a)

scoped instance dedekind (a : I) : IsDedekindDomain (Cover 43 (curve i br a)) :=
  cover_dedekind 43 (fun e => pow_ne_zero 2 (nz i br a) ((sq i br a).trans e))

theorem fe (a : I) : base i a (d hv br) = curve i br a :=
  curve_map (E 301) h hv br odd (primitive i a)

include hv in
theorem sign (a : I) : loc i a (β br) = ordinate i br a := by
  rw [←beta_eq hv br]
  exact VariableSplitWittDisk.sign (E 301) h hv br odd (primitive i a)

abbrev character (a : I) :=
  VariableSplitSigned.signedCharacter 43 (sq i br a) (nz i br a)
abbrev gen (a : I) := VariableSplitStable.generator 43 (ordinate i br a) (sq i br a)

theorem generator_nonzero (a : I) : character i br a (gen i br a) ≠ 1 :=
  VariableSplitAssembly.nonzero h br odd (primitive i a) (VariableR301DepthDigits.shifts _ _)

theorem tame_fixed (a : I) :
    (VariableR301WittPlaces.tame M).toRingHom (ordinate i br a) = ordinate i br a :=
  VariableR301WittPlaces.fixed M _

theorem compat (a : I) (x : E 301) :
    loc i a (σ x) = (VariableR301WittPlaces.tame M).toRingHom (loc i a x) :=
  VariableR301WittPlaces.compat (primitive i a) x

theorem first_test : VariableSplitWitt.TestAt h br odd (hw 0) := by
  generalize_proofs
  simpa only [first] using VariableR301DepthDigits.terminal br

#print axioms fe
#print axioms sign
#print axioms generator_nonzero
#print axioms first_test
#print axioms compat

end
end Proofs.Beal.VariableR301DepthBranch
