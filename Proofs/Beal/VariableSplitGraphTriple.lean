module

public import Proofs.Beal.VariableSplitGraphProduct
import Mathlib.Tactic

/-! # A principal product of three graphs certified by the quadratic norm -/

@[expose] public section
namespace Proofs.Beal.VariableSplitGraphTriple
open Polynomial VariableCover VariableMumford VariableSplitGraphProduct
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1000000
variable {k : Type*} [Field k] {N : ℕ} {d : k}
local notation "ev" => atX N d
local notation "G" => graph N d
local notation "Y" => y N d
local notation "D" => branchPolynomial N (-d)

variable {u v w t l r a b : k[X]}

theorem covers (h₁ : u ∣ a+b*v) (h₂ : w ∣ a+b*t) (h₃ : l ∣ a+b*r)
    (c₁ : IsCoprime u w) (c₂ : IsCoprime u l) (c₃ : IsCoprime w l) :
    Ideal.span {ev a+ev b*Y} ≤ G u v*G w t*G l r := by
  have h : IsCoprime (G u v*G w t) (G l r) :=
    (coprime c₂).mul_left (coprime c₃)
  rw [Ideal.mul_eq_inf_of_isCoprime h,
    Ideal.mul_eq_inf_of_isCoprime (coprime c₁)]
  exact le_inf (le_inf ((Ideal.span_singleton_le_iff_mem _).mpr (contains h₁))
    ((Ideal.span_singleton_le_iff_mem _).mpr (contains h₂)))
    ((Ideal.span_singleton_le_iff_mem _).mpr (contains h₃))

theorem bound (u₀ : u ∣ D-v^2) (w₀ : w ∣ D-t^2) (l₀ : l ∣ D-r^2) :
    G u v*G w t*G l r * (G u (-v)*G w (-t)*G l (-r)) ≤ Ideal.span {ev (u*w*l)} := by
  rw [mul_mul_mul_comm, mul_mul_mul_comm (G u v) (G w t) (G u (-v)),
    map_mul,map_mul,←Ideal.span_singleton_mul_span_singleton,
    ←Ideal.span_singleton_mul_span_singleton]
  exact Ideal.mul_mono (Ideal.mul_mono (bounded u₀) (bounded w₀)) (bounded l₀)

variable [IsDedekindDomain (Cover N d)]

theorem principal (u₀ : u ∣ D-v^2) (w₀ : w ∣ D-t^2) (l₀ : l ∣ D-r^2)
    (h₁ : u ∣ a+b*v) (h₂ : w ∣ a+b*t) (h₃ : l ∣ a+b*r)
    (c₁ : IsCoprime u w) (c₂ : IsCoprime u l) (c₃ : IsCoprime w l)
    (nz : u*w*l ≠ 0) {s : k} (hs : s ≠ 0)
    (norm : a^2-D*b^2 = C s*(u*w*l)) :
    G u v*G w t*G l r = Ideal.span {ev a+ev b*Y} := by
  have e : (ev a+ev b*Y)*(ev a+ev (-b)*Y) = ev (C s) * ev (u*w*l) := by
    rw [←map_mul,←norm,map_sub,map_pow,map_mul,map_pow,atX_branch,map_neg]
    ring
  have z : ev (C s) ≠ 0 := eval_nonzero (C_ne_zero.mpr hs)
  apply equal_of_product (covers h₁ h₂ h₃ c₁ c₂ c₃)
    (covers (v:= -v) (t:= -t) (r:= -r) (a:=a) (b:= -b)
      (by simpa using h₁) (by simpa using h₂) (by simpa using h₃) c₁ c₂ c₃)
  · rw [Ideal.zero_eq_bot,Ne,Ideal.span_singleton_eq_bot]
    exact right_ne_zero_of_mul (e.symm ▸ mul_ne_zero z (eval_nonzero nz))
  · rw [Ideal.span_singleton_mul_span_singleton,e,
      Ideal.span_singleton_mul_left_unit (IsUnit.map ev (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hs)))]
    exact bound u₀ w₀ l₀

#print axioms covers
#print axioms principal

end
end Proofs.Beal.VariableSplitGraphTriple
