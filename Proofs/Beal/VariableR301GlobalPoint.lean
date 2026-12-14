module

public import Proofs.Beal.VariableR301GlobalCurve
import Mathlib.Tactic

/-! # Tame invariance of the global class for signature (7,7,43) -/

@[expose] public section
namespace Proofs.Beal.VariableR301GlobalPoint
open NumberField VariableCover VariableRealFactor VariableCusp
open VariableOrbitUnits (E)
open VariableAwayAssembly (real)
open VariableR301GlobalField VariableR301GlobalCurve
open VariableLocalization VariableDescent
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

local notation "K" => E 301

variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {7} ℚ B]
    [IsCMField B] {v : B} {hv : IsPrimitiveRoot v 7} {br : Branch}
    {P P₀ : Option (F B × F B)} {a b : ℤ}

theorem fixed_point {e : F B} [IsDedekindDomain (Cover 43 (real K h hv e))]
    (onP : OnCurve 43 e P) :
    classMap 43 δ (tame_real hv e) (globalPointClass (real K h hv) onP) =
      globalPointClass (real K h hv) onP := by
  cases P with
  | none =>
    change classMap 43 δ (tame_real hv e) 1=1
    exact map_one _
  | some p =>
    obtain ⟨x,y⟩ := p
    change x^43=y^2-e at onP
    have hc : (real K h hv x)^43=(real K h hv y)^2-real K h hv e := by
      rw [←map_pow,onP,map_sub,map_pow]
    exact point_class_map 43 δ (tame_real hv e) _ _ hc _ _ hc (tame_real hv x) (tame_real hv y)

variable (global : Global hv 43 a b br P P₀)

/-- Both points come from the same real field, so their quotient class
is fixed by the tame generator independently of all local choices. -/
abbrev W : ClassGroup (Cover 43 (d hv br)) :=
  globalPointClass (real K h hv) (global.onCurve odd).1 /
  globalPointClass (real K h hv) (global.onCurve odd).2

theorem fixed : classMap 43 δ (sd hv br) (W global)=W global := by
  unfold W
  rw [map_div,fixed_point,fixed_point]

theorem fixed_of_division (n : ℕ) (Q : ClassGroup (Cover 43 (d hv br)))
    (eq : (diff hv br)^[n] Q = W global) :
    classMap 43 δ (sd hv br) ((diff hv br)^[n] Q)=(diff hv br)^[n] Q := by
  rw [eq,fixed]

#print axioms fixed
#print axioms fixed_of_division

end
end Proofs.Beal.VariableR301GlobalPoint
