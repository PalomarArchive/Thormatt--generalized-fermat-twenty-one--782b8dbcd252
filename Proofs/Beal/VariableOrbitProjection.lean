module

public import Proofs.Beal.VariableOrbitHilbert
import Mathlib.Tactic

/-! # Descent of a simultaneous fixed, inverted and tame eigenclass -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjection
open VariableCover VariableDetection VariableLocalization
open VariableOrbitSymbolAction (act component)
open VariableOrbitAdmissible (halves)
open VariableExclusion (powerClass)
open VariableOrbitInflation
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {q : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {h j s : E ≃+* E} {H J S : L ≃+* L}

def project (q : ℕ) (j : E ≃+* E) (a : Eˣ) := (a / Units.map j.toMonoidHom a)^((q+1)/2)

theorem symmetrize [Fact (Odd q)]
    (ex : ∀ x, H (algebraMap E L x) = algebraMap E L (h x))
    (hh : Function.Involutive h)
    {c : PowerClasses q L} (pos : act q H c = c)
    {a : Eˣ} (e : res q E L (powerClass q a) = c) :
    ∃ y : Eˣ, res q E L (powerClass q y) = c ∧
      act q h (powerClass q y) = powerClass q y := by
  refine ⟨(a * Units.map h.toMonoidHom a)^((q+1)/2),?_,?_⟩
  · rw [map_pow,map_mul,←component,map_pow,map_mul,←extend ex,e,pos,halves]
  · rw [map_pow,map_mul,←component,map_pow,map_mul,involution h hh,mul_comm (act q h (powerClass q a)) (powerClass q a)]

theorem project_res [Fact (Odd q)]
    (ex : ∀ x, J (algebraMap E L x) = algebraMap E L (j x))
    {c : PowerClasses q L} (neg : act q J c = c⁻¹)
    {y : Eˣ} (e : res q E L (powerClass q y) = c) :
    res q E L (powerClass q (project q j y)) = c := by
  rw [project,map_pow,_root_.map_div (powerClass q) y (Units.map j.toMonoidHom y),
    ←component,map_pow,_root_.map_div (res q E L),←extend ex,e,neg,div_inv_eq_mul,halves]

theorem project_fixed (comm : Function.Commute h j) {y : Eˣ}
    (fix : act q h (powerClass q y) = powerClass q y) :
    act q h (powerClass q (project q j y)) = powerClass q (project q j y) := by
  rw [project,map_pow,_root_.map_div (powerClass q) y (Units.map j.toMonoidHom y),
    ←component,map_pow,_root_.map_div (act q h),VariableOrbitInflation.commute h j comm,fix]

variable [FiniteDimensional E L] [IsGalois E L]

theorem lift_weight [NeZero q] [Fact (Odd q)]
    (ex : ∀ x, H (algebraMap E L x) = algebraMap E L (h x))
    (hc : ∀ (g : Gal(L/E)) (x : L), H (g x) = g (H x))
    {ξ : L} (hξ : IsPrimitiveRoot ξ q) (hi : H ξ = ξ⁻¹)
    (es : ∀ x, S (algebraMap E L x) = algebraMap E L (s x))
    (comm : Function.Commute h s) {b : ℕ}
    {c : PowerClasses q L} (wt : act q S c = c^b)
    {d : PowerClasses q E} (e : res q E L d = c)
    (fix : act q h d = d) : act q s d = d^b := by
  apply div_eq_one.mp
  apply injective_fixed ex hc hξ hi
  · rw [_root_.map_div (act q h),VariableOrbitInflation.commute h s comm,map_pow,fix]
  · rw [_root_.map_div (res q E L),←extend es,map_pow,e,wt,div_self']

variable [IsCyclic Gal(L/E)]

theorem descend [Fact q.Prime] [Fact (Odd q)] {τ : Gal(L/E)} (gen : ∀ g, g ∈ Subgroup.zpowers τ)
    (ex : ∀ x, H (algebraMap E L x) = algebraMap E L (h x))
    (hc : ∀ (g : Gal(L/E)) (x : L), H (g x) = g (H x))
    {ξ : L} (hξ : IsPrimitiveRoot ξ q) (hi : H ξ = ξ⁻¹)
    (es : ∀ x, S (algebraMap E L x) = algebraMap E L (s x))
    (ej : ∀ x, J (algebraMap E L x) = algebraMap E L (j x))
    (hh : Function.Involutive h) (cs : Function.Commute h s) (cj : Function.Commute h j)
    {b : ℕ} {c : PowerClasses q L} (fixed : act q τ.toRingEquiv c = c)
    (pos : act q H c = c) (neg : act q J c = c⁻¹) (wt : act q S c = c^b) :
    ∃ y : Eˣ, res q E L (powerClass q y) = c ∧ res q E L (powerClass q (project q j y)) = c ∧
      act q s (powerClass q (project q j y)) = powerClass q (project q j y)^b := by
  obtain ⟨a,ha⟩ := VariableOrbitHilbert.descend gen hc hξ hi fixed pos
  obtain ⟨y,e,fix⟩ := symmetrize ex hh pos ha
  have r := project_res ej neg e
  exact ⟨y,e,r,lift_weight ex hc hξ hi es cs wt r (project_fixed cj fix)⟩

#print axioms lift_weight
#print axioms descend
end
end Proofs.Beal.VariableOrbitProjection
