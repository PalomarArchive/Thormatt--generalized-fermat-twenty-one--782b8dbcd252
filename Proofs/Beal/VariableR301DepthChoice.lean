module

public import Proofs.Beal.VariableR301DepthDigits
public import Proofs.Beal.VariableR301WittPlaces
import Mathlib.Tactic

/-! # One finite sample field for all six seventh roots -/

@[expose] public section
namespace Proofs.Beal.VariableR301DepthChoice
open VariableR301GlobalField VariableAmbient VariableCover VariableLocalization
open VariableOrbitUnits (E)
open VariableOrbitInvisible (LocallyTrivial)
open VariableAwayAssembly (f)
open VariableR301WittPlaces (residue residue_primitive)
open scoped VariableAmbient VariableWitt
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

abbrev I := Fin 6
abbrev w (a : I) := residue (ZMod 43) a
theorem hw (a : I) : IsPrimitiveRoot (w a) 7 := residue_primitive _ a
theorem first : w 0 = 4 := by decide

variable {M : Type} [Field M] [Finite M] [CharP M 43] (i : ZMod 43 →+* M)

omit [Finite M] [CharP M 43] in
theorem primitive (a : I) : IsPrimitiveRoot (i (w a)) 7 :=
  (hw a).map_of_injective i.injective

abbrev loc (a : I) : E 301 →+* T 43 M := f (E 301) h (primitive i a)
abbrev base (a : I) : k →+* T 43 M :=
  VariableSplitWittDisk.baseMap (E 301) h (primitive i a)

theorem square (a : I) : (loc i a).comp (algebraMap k (E 301)) = base i a := rfl

theorem loc_eq (a : I) : loc i a = f (E 301) h (residue_primitive M a) := by
  have eq : i (w a) = residue M a := by rw [w,residue,map_pow,map_ofNat]; rfl
  unfold loc
  generalize_proofs
  simp only [eq]

theorem six {x : PowerClasses 43 (E 301)} (kill : ∀ a, powerMap 43 (loc i a) x=1) :
    LocallyTrivial 43 x := by
  apply VariableR301WittPlaces.six M
  intro a
  rw [←loc_eq i a]
  exact kill a

theorem choose {P : Prop}
    (all : ∀ (L : Type) [Field L] [Finite L] [CharP L 43] (u : ZMod 43 →+* L),
      VariableSplitSamples.Solves 43 u → P) : P := by
  obtain ⟨L,fl,fin,cp,u,solves⟩ := VariableSplitSamples.finite_extension 43 (ZMod 43)
  exact all L u solves

#print axioms square
#print axioms six
#print axioms choose

end
end Proofs.Beal.VariableR301DepthChoice
