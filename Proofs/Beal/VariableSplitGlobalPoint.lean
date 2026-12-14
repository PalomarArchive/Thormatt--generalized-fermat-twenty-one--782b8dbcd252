module

public import Proofs.Beal.VariableSplitGlobalCurve
import Mathlib.Tactic

/-! # Tame invariance of the global point pair

Both points have coordinates in the real seventh cyclotomic subfield.
The resulting quotient class is independent of the localization.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitGlobalPoint
open NumberField VariableCover VariableRealFactor VariableCusp
open VariableR203OrbitUnits (E)
open VariableAwayAssembly (real)
open VariableSplitGlobalField VariableSplitGlobalCurve
open VariableLocalization VariableDescent
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {7} ℚ B]
    [IsCMField B] {v : B} {hv : IsPrimitiveRoot v 7} {br : Branch}
    {P P₀ : Option (F B × F B)} {a b : ℤ}

theorem fixed_point {e : F B} [IsDedekindDomain (Cover 29 (real E h hv e))]
    (onP : OnCurve 29 e P) :
    classMap 29 δ (tame_real hv e) (globalPointClass (real E h hv) onP) =
      globalPointClass (real E h hv) onP := by
  cases P with
  | none =>
    change classMap 29 δ (tame_real hv e) 1 = 1
    exact map_one _
  | some p =>
    obtain ⟨x,y⟩ := p
    change x^29 = y^2-e at onP
    have hc : (real E h hv x)^29 = (real E h hv y)^2 - real E h hv e := by
      rw [←map_pow,onP,map_sub,map_pow]
    exact point_class_map 29 δ (tame_real hv e) _ _ hc _ _ hc (tame_real hv x) (tame_real hv y)

variable (global : Global hv 29 a b br P P₀)

abbrev W : ClassGroup (Cover 29 (d hv br)) :=
  globalPointClass (real E h hv) (global.onCurve odd).1 /
  globalPointClass (real E h hv) (global.onCurve odd).2

theorem fixed : classMap 29 δ (sd hv br) (W global) = W global := by
  unfold W
  rw [map_div,fixed_point,fixed_point]

theorem fixed_of_division (n : ℕ) (Q : ClassGroup (Cover 29 (d hv br)))
    (eq : (diff hv br)^[n] Q = W global) :
    classMap 29 δ (sd hv br) ((diff hv br)^[n] Q) = (diff hv br)^[n] Q := by
  rw [eq,fixed]

#print axioms fixed
#print axioms fixed_of_division
end
end Proofs.Beal.VariableSplitGlobalPoint
