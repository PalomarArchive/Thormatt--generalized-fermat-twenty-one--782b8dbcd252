module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Restriction and cyclic difference of the projected Steinberg cochain

Coordinates are taken in a field of odd characteristic or characteristic
zero. The antisymmetric defect is compatible with any finite exterior
certificate. Restrict to the kernel of the first character and use
inverse conjugation for the action on characters.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitCocycle
noncomputable section
variable {G F : Type*} [Group G] [Field F] [NeZero (2:F)]

def Law (m : G → F) : Prop := ∀ g t, m (g*t) = m g + m t

def wedge (m n : G → F) (g t : G) := m g * n t - n g * m t

def Defect (C m n : G → F) : Prop :=
  ∀ g t, C (g*t) - C g - C t = wedge m n g t / 2

def alternating (c m n : G → F) (g : G) := c g + m g*n g/2

theorem single {m n c : G → F} (hm : Law m) (hn : Law n)
    (hc : ∀ g t, c (g*t) - c g - c t = -(n g)*m t) :
    Defect (alternating c m n) m n := by
  intro g t
  unfold alternating wedge
  rw [hm,hn]
  have h : (2:F) ≠ 0 := NeZero.ne _
  field_simp
  linear_combination 2 * hc g t

omit [NeZero (2:F)] in
theorem weighted {ι : Type*} [Fintype ι] (a : ι → F) (m n C : ι → G → F)
    (T η : G → F) (defects : ∀ i, Defect (C i) (m i) (n i))
    (boundary : ∀ g t, ∑ i, a i * wedge (m i) (n i) g t = wedge T η g t) :
    Defect (fun g => ∑ i, a i * C i g) T η := by
  intro g t
  rw [←boundary,Finset.sum_div,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [←mul_sub,←mul_sub,defects i,mul_div_assoc]

variable {C T η : G → F} (h : Defect C T η) (hT : Law T) (hη : Law η)

include h in
omit [NeZero (2:F)] in
theorem restriction {g t : G} (hg : T g = 0) (ht : T t = 0) :
    -C (g*t) = -C g + -C t := by
  have e := h g t
  rw [wedge,hg,ht,zero_mul,mul_zero,sub_zero,zero_div] at e
  linear_combination -e

omit [NeZero (2:F)] in
private theorem conj (m : G → F) (hm : Law m) (g t : G) : m (t⁻¹*g*t) = m g := by
  have e := hm t (t⁻¹*g*t)
  rw [←mul_assoc t, mul_inv_cancel_left] at e
  rw [hm g t,add_comm (m g)] at e
  exact (add_left_cancel e).symm

include h hT hη in
theorem difference {g τ : G} (hg : T g = 0) (ht : T τ = 1) :
    -C (τ⁻¹*g*τ) - -C g = η g := by
  have e := h τ (τ⁻¹*g*τ)
  rw [←mul_assoc τ, mul_inv_cancel_left,wedge,conj T hT,conj η hη,hg,ht] at e
  have r := h g τ
  rw [wedge,ht,hg] at r
  have nz : (2:F) ≠ 0 := NeZero.ne _
  field_simp at e r
  apply mul_left_cancel₀ nz
  linear_combination e - r

#print axioms single
#print axioms weighted
#print axioms restriction
#print axioms difference
end
end Proofs.Beal.VariableSplitCocycle
