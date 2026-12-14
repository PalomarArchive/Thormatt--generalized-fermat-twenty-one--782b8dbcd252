module

public import Proofs.Beal.VariableSplitGraphRotation
public import Proofs.Beal.VariableSplitGraphTriple
import Mathlib.Tactic

/-! # Read a division step without a simplicity assumption on the roots -/

@[expose] public section
namespace Proofs.Beal.VariableSplitGraphStep
open Polynomial VariableCover VariableMumford VariableSplitGraphProduct VariableSplitGraphTriple VariableSplitGraphRotation
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1000000
variable {k : Type*} [Field k] {N : ℕ} {d : k}
local notation "ev" => atX N d
local notation "G" => graph N d
local notation "Y" => y N d
local notation "D" => branchPolynomial N (-d)

variable [IsDedekindDomain (Cover N d)]
variable {u v w t l r a b : k[X]}

theorem relation (u₀ : u ∣ D-v^2) (w₀ : w ∣ D-t^2) (l₀ : l ∣ D-r^2)
    (h₁ : u ∣ a+b*v) (h₂ : w ∣ a-b*t) (h₃ : l ∣ a-b*r)
    (c₁ : IsCoprime u w) (c₂ : IsCoprime u l) (c₃ : IsCoprime w l)
    (nz : u*w*l ≠ 0) {s : k} (hs : s ≠ 0)
    (norm : a^2-D*b^2 = C s*(u*w*l)) :
    cl N d u v / cl N d w t = cl N d l r := by
  have ep := principal (v:=v) (t:= -t) (r:= -r) u₀ (by simpa using w₀) (by simpa using l₀)
    h₁ (by simpa [sub_eq_add_neg] using h₂) (by simpa [sub_eq_add_neg] using h₃)
    c₁ c₂ c₃ nz hs norm
  have em := principal (v:= -v) (t:=t) (r:=r) (a:=a) (b:= -b)
    (by simpa using u₀) w₀ l₀ (by simpa using h₁) (by simpa [sub_eq_add_neg] using h₂)
    (by simpa [sub_eq_add_neg] using h₃) c₁ c₂ c₃ nz hs (by simpa using norm)
  have e : (ev a+ev b*Y)*(ev a+ev (-b)*Y) = ev (C s)*ev (u*w*l) := by
    rw [←map_mul,←norm,map_sub,map_pow,map_mul,map_pow,atX_branch,map_neg]
    ring
  have eq : Ideal.span {ev u} = G u v * G u (-v) := by
    apply equal_of_product (bounded u₀) (Ideal.mul_mono (bounded w₀) (bounded l₀))
    · exact mul_ne_zero (mul_ne_zero (graph_ne_zero _ _) (graph_ne_zero _ _))
        (mul_ne_zero (graph_ne_zero _ _) (graph_ne_zero _ _))
    · rw [←mul_assoc (G u v * G u (-v)),mul_mul_mul_comm (G u v) (G u (-v)),
        mul_mul_mul_comm (G u v * G w t) (G u (-v) * G w (-t)),
        Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton,
        ←map_mul,←map_mul]
      rw [show ev (u*(w*l))=ev (u*w*l) by rw [mul_assoc]]
      rw [show G u v * G w t * G l r * (G u (-v) * G w (-t) * G l (-r)) =
          G u v * G w (-t) * G l (-r) * (G u (-v) * G w t * G l r) by ac_rfl,
        ep,em,Ideal.span_singleton_mul_span_singleton,e,
        Ideal.span_singleton_mul_left_unit (((isUnit_iff_ne_zero.mpr hs).map C).map ev)]
  have ci : cl N d u v * cl N d u (-v) = 1 := by
    rw [cl,cl,←map_mul]
    exact (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨_,eq.symm⟩⟩
  have cm : cl N d u (-v) * cl N d w t * cl N d l r = 1 := by
    rw [cl,cl,cl,←map_mul,←map_mul]
    exact (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨_,em⟩⟩
  apply (div_eq_iff_eq_mul).mpr
  calc
    _ = cl N d u v * (cl N d u (-v) * cl N d w t * cl N d l r) := by rw [cm,mul_one]
    _ = _ := by rw [←mul_assoc,←mul_assoc,ci,one_mul,mul_comm]

#print axioms relation

end
end Proofs.Beal.VariableSplitGraphStep
