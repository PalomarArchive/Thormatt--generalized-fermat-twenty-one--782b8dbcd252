module

public import Proofs.Beal.SeventeenParityValues
import Mathlib.Tactic

/-! # Integral smoothing of the first Bernoulli sum

Multiplication by r permutes the residues of conductor f. The carry
in that multiplication represents (r χ(r) − 1) B₁,χ without division.
This works for any character, including one with conductor divisible by
the residue characteristic. One exceptional factor will use f B₁,χ.
-/

@[expose] public section
namespace Proofs.Beal.VariableR1379Smoothing
open Finset DirichletCharacter
open SeventeenParityValues (firstBernoulli)
noncomputable section
set_option maxHeartbeats 1000000

variable {f : ℕ} [NeZero f]

theorem integral (χ : DirichletCharacter ℂ f) (r : ℕ) (hr : r.Coprime f) :
    (r * χ (r : ZMod f) - 1) * firstBernoulli χ =
      χ (r : ZMod f) * ∑ j : ZMod f, ((r*j.val/f : ℕ) : ℂ) * χ j := by
  have u : IsUnit (r : ZMod f) := (ZMod.isUnit_iff_coprime ..).mpr hr
  have eq : ∑ j : ZMod f, (j.val : ℂ) * χ j =
      ∑ j : ZMod f, (((r : ZMod f)*j).val : ℂ) * χ ((r : ZMod f)*j) := by
    apply Fintype.sum_equiv u.unit.mulLeft.symm
    intro j
    generalize h : u.unit.mulLeft.symm j = k
    have hk := u.unit.mulLeft.symm_apply_eq.mp h
    change j = (r : ZMod f)*k at hk
    rw [hk]
  have hf : (f:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [firstBernoulli,←mul_div_assoc,div_eq_iff hf,sub_mul,one_mul]
  nth_rw 2 [eq]
  rw [mul_sum,←sum_sub_distrib,mul_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  have modval : ((r : ZMod f)*j).val = r*j.val%f := by
    rw [← ZMod.natCast_zmod_val j,← Nat.cast_mul,ZMod.val_natCast,ZMod.natCast_zmod_val]
  have carry := congrArg (Nat.cast : ℕ → ℂ) (Nat.mod_add_div (r*j.val) f)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at carry
  rw [map_mul,modval]
  linear_combination -χ (r : ZMod f) * χ j * carry

theorem scaled (χ : DirichletCharacter ℂ f) :
    f * firstBernoulli χ = ∑ j : ZMod f, (j.val : ℂ) * χ j := by
  rw [firstBernoulli,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _))]

theorem as_range (χ : DirichletCharacter ℂ f) (w : ℕ → ℕ) :
    (∑ j : ZMod f, (w j.val : ℂ) * χ j) =
      ∑ a ∈ range f, (w a : ℂ) * χ (a : ZMod f) := by
  cases f with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    change (w j.val : ℂ) * χ j = (w j.val : ℂ) * χ ((j.val : ℕ) : ZMod (n+1))
    rw [ZMod.natCast_zmod_val]

#print axioms integral
#print axioms scaled
#print axioms as_range
end
end Proofs.Beal.VariableR1379Smoothing
