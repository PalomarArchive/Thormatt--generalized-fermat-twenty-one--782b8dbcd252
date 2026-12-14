module

public import Proofs.Beal.VariableSplitDepthProfile
public import Proofs.Beal.VariableSplitGlobalPoint
import Mathlib.Tactic

/-! # At terminal depth the first residue root excludes a trivial character -/

@[expose] public section
namespace Proofs.Beal.VariableSplitDepthEndpoint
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

open VariableSplitDepthSeven (prim shifts)

include solves in
theorem excluded (global : Global hv 29 a b br U U₀) (P : G)
    (eq : (diff hv br)^[28*br.depth 29 a b] P = W global) (triv : charAt hv br P = 1) : False := by
  let hi := prim.map_of_injective i.injective
  let _ := local_dedekind h br odd hi
  obtain ⟨e,A,root,test⟩ := profile E h hv br odd solves prim global (hb hv br) (beta_eq hv br) _ P eq
  refine VariableSplitDepthWitt.endpoint h br odd hi (shifts h br odd i).1 _ A root ?_
    (test (VariableSplitDepthDigits.at_first h br odd))
  exact e.trans ((congrArg (powerMap 29 (f E h hi)) triv).trans (map_one _))

#print axioms excluded
end
end Proofs.Beal.VariableSplitDepthEndpoint
