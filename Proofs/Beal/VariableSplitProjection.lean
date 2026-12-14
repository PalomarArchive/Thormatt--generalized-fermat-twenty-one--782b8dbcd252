module

public import Proofs.Beal.VariableSplitHilbert
import Mathlib.Tactic

/-! # Projecting a descended class before comparing eigenvalues

Symmetrization and antisymmetrization preserve the given class
upstairs. The remaining eigenvalue identity holds downstairs by
injectivity on the invariant part of restriction.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitProjection
open VariableCover VariableSplitInflation
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 1200000

variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {h j s : E ≃+* E} {H J S : L ≃+* L}

def project (j : E ≃+* E) (a : Eˣ) := (a / Units.map j.toMonoidHom a)^15

theorem symmetrize
    (ex : ∀ x, H (algebraMap E L x) = algebraMap E L (h x))
    (hh : Function.Involutive h)
    {c : PowerClasses 29 L} (pos : act H c = c)
    {a : Eˣ} (e : res E L (powerClass 29 a) = c) :
    ∃ y : Eˣ, res E L (powerClass 29 y) = c ∧
      act h (powerClass 29 y) = powerClass 29 y := by
  refine ⟨(a * Units.map h.toMonoidHom a)^15,?_,?_⟩
  · rw [map_pow,map_mul,←component,map_pow,map_mul,←extend ex,e,pos,halves]
  · rw [map_pow,map_mul,←component,map_pow,map_mul,involution h hh,mul_comm (act h (powerClass 29 a)) (powerClass 29 a)]

theorem project_res
    (ex : ∀ x, J (algebraMap E L x) = algebraMap E L (j x))
    {c : PowerClasses 29 L} (neg : act J c = c⁻¹)
    {y : Eˣ} (e : res E L (powerClass 29 y) = c) :
    res E L (powerClass 29 (project j y)) = c := by
  rw [project,map_pow,_root_.map_div (powerClass 29) y (Units.map j.toMonoidHom y),
    ←component,map_pow,_root_.map_div (res E L),←extend ex,e,neg,div_inv_eq_mul,halves]

theorem project_fixed (comm : Function.Commute h j) {y : Eˣ}
    (fix : act h (powerClass 29 y) = powerClass 29 y) :
    act h (powerClass 29 (project j y)) = powerClass 29 (project j y) := by
  rw [project,map_pow,_root_.map_div (powerClass 29) y (Units.map j.toMonoidHom y),
    ←component,map_pow,_root_.map_div (act h),VariableSplitInflation.commute h j comm,fix]

variable [FiniteDimensional E L] [IsGalois E L]

theorem lift_weight
    (ex : ∀ x, H (algebraMap E L x) = algebraMap E L (h x))
    (hc : ∀ (g : Gal(L/E)) (x : L), H (g x) = g (H x))
    {ξ : L} (hξ : IsPrimitiveRoot ξ 29) (hi : H ξ = ξ⁻¹)
    (es : ∀ x, S (algebraMap E L x) = algebraMap E L (s x))
    (comm : Function.Commute h s) {b : ℕ}
    {c : PowerClasses 29 L} (wt : act S c = c^b)
    {d : PowerClasses 29 E} (e : res E L d = c)
    (fix : act h d = d) : act s d = d^b := by
  apply div_eq_one.mp
  apply injective_fixed ex hc hξ hi
  · rw [_root_.map_div (act h),VariableSplitInflation.commute h s comm,map_pow,fix]
  · rw [_root_.map_div (res E L),←extend es,map_pow,e,wt,div_self']

variable [IsCyclic Gal(L/E)]

theorem descend {τ : Gal(L/E)} (gen : ∀ g, g ∈ Subgroup.zpowers τ)
    (ex : ∀ x, H (algebraMap E L x) = algebraMap E L (h x))
    (hc : ∀ (g : Gal(L/E)) (x : L), H (g x) = g (H x))
    {ξ : L} (hξ : IsPrimitiveRoot ξ 29) (hi : H ξ = ξ⁻¹)
    (es : ∀ x, S (algebraMap E L x) = algebraMap E L (s x))
    (ej : ∀ x, J (algebraMap E L x) = algebraMap E L (j x))
    (hh : Function.Involutive h) (cs : Function.Commute h s) (cj : Function.Commute h j)
    {b : ℕ} {c : PowerClasses 29 L} (fixed : act τ.toRingEquiv c = c)
    (pos : act H c = c) (neg : act J c = c⁻¹) (wt : act S c = c^b) :
    ∃ y : Eˣ, res E L (powerClass 29 y) = c ∧ res E L (powerClass 29 (project j y)) = c ∧
      act s (powerClass 29 (project j y)) = powerClass 29 (project j y)^b := by
  obtain ⟨a,ha⟩ := VariableSplitHilbert.descend gen hc hξ hi fixed pos
  obtain ⟨y,e,fix⟩ := symmetrize ex hh pos ha
  have r := project_res ej neg e
  exact ⟨y,e,r,lift_weight ex hc hξ hi es cs wt r (project_fixed cj fix)⟩

#print axioms lift_weight
#print axioms descend
end
end Proofs.Beal.VariableSplitProjection
