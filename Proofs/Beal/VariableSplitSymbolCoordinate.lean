module

public import Proofs.Beal.VariableSplitSymbolCochain
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Tactic

/-! # A Kummer coordinate on the whole base field

Extend an automorphism to an algebraic closure. Its scalar on a q-th
root of x is independent of the choice of root, since the base contains
μ_q. The exponent is additive on products of nonzero elements. Setting
the value at zero to zero avoids auxiliary units in a formal identity.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolCoordinate
open VariableSplitSymbolCochain
noncomputable section
set_option maxHeartbeats 900000

variable {E M : Type*} [Field E] [Field M] [Algebra E M] {q : ℕ} [NeZero q]

def Functional (φ : E → ZMod q) : Prop :=
  φ 0 = 0 ∧ ∀ x y, x ≠ 0 → y ≠ 0 → φ (x*y) = φ x + φ y

theorem prescribe [IsAlgClosed M] {ξ : E} (prim : IsPrimitiveRoot ξ q) (g : Gal(M/E)) :
    ∃ φ : E → ZMod q, Functional φ ∧ ∀ (x : E) (a : M),
      a^q = algebraMap E M x → g a = (algebraMap E M ξ)^(φ x).val * a := by
  classical
  let f := algebraMap E M
  have hξ := prim.map_of_injective f.injective
  choose r hr using fun x : E => IsAlgClosed.exists_pow_nat_eq (f x) (NeZero.pos q)
  have rn (x : E) (hx : x ≠ 0) : r x ≠ 0 := by
    intro e
    have h := hr x
    rw [e,zero_pow (NeZero.ne q)] at h
    exact hx (f.map_eq_zero_iff.mp h.symm)
  have rt (x : E) (hx : x ≠ 0) : (g (r x)/r x)^q = 1 := by
    rw [div_pow,←map_pow,hr]
    rw [show g (f x) = f x from g.commutes x,div_self ((map_ne_zero_iff _ f.injective).mpr hx)]
  let φ := fun x => if h : x = 0 then (0 : ZMod q) else digit hξ (rt x h)
  have independent (x : E) (a : M) (ha : a^q = f x) :
      g a = (f ξ)^(φ x).val * a := by
    by_cases h : x = 0
    · rw [h,map_zero] at ha
      have z := eq_zero_of_pow_eq_zero ha
      rw [z,map_zero,mul_zero]
    have e : g (r x) = (f ξ)^(φ x).val * r x := by
      rw [show φ x = digit hξ (rt x h) from dite_eq_right h]
      exact (div_eq_iff (rn x h)).mp (digit_spec hξ (rt x h))
    have unit : (a/r x)^q = 1 := by rw [div_pow,ha,←hr,div_self (pow_ne_zero q (rn x h))]
    obtain ⟨i,_,hi⟩ := hξ.eq_pow_of_pow_eq_one unit
    have r' := (div_eq_iff (rn x h)).mp hi.symm
    rw [r',map_mul,map_pow,show g (f ξ) = f ξ from g.commutes ξ,e]
    ring
  refine ⟨φ,⟨dite_eq_left rfl,?_⟩,independent⟩
  intro x y hx hy
  apply VariableSplitSymbolCochain.unique hξ
  apply mul_right_cancel₀ (mul_ne_zero (rn x hx) (rn y hy))
  have e : (r x*r y)^q = f (x*y) := by rw [mul_pow,hr,hr,map_mul]
  rw [←independent _ _ e,map_mul,independent _ _ (hr x),independent _ _ (hr y),pow_add_mod hξ]
  ring

theorem coordinate [Algebra.IsAlgebraic E M] {ξ : E} (prim : IsPrimitiveRoot ξ q)
    (g : Gal(M/E)) :
    ∃ φ : E → ZMod q, Functional φ ∧ ∀ (x : E) (a : M),
      a^q = algebraMap E M x → g a = (algebraMap E M ξ)^(φ x).val * a := by
  let Ω := AlgebraicClosure M
  obtain ⟨φ,hφ,spec⟩ := prescribe prim (g.liftNormal Ω)
  refine ⟨φ,hφ,fun x a ha => ?_⟩
  have e : (algebraMap M Ω a)^q = algebraMap E Ω x := by
    rw [←map_pow,ha,←IsScalarTower.algebraMap_apply E M Ω]
  apply (algebraMap M Ω).injective
  rw [←g.liftNormal_commutes Ω,spec x _ e,map_mul,map_pow,←IsScalarTower.algebraMap_apply E M Ω]

#print axioms prescribe
#print axioms coordinate

end
end Proofs.Beal.VariableSplitSymbolCoordinate
