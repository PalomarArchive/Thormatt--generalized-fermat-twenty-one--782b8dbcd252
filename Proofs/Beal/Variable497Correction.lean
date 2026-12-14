module

public import Proofs.Beal.Variable497Parity
import all Proofs.Beal.Variable497Parity
import all Proofs.Beal.SeventeenLogDistribution
import Mathlib.Tactic

/-! # Corrected logarithms at conductor 497

At conductor 7, tripling the exponent gives one factor for each of
the 70 lifts. Symmetry cancels this correction at the other conductors.
-/

@[expose] public section
namespace Proofs.Beal.Variable497Correction

open Finset DirichletCharacter ZMod
open Variable497Zeta (Character)
open Variable497Parity (primitiveLog)
open SeventeenLogDistribution
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

def extra (χ : Character) : ℂ :=
  if χ.conductor = 7 then
    1 - χ.primitiveCharacter (71 : ZMod χ.conductor) + 70 * (χ.primitiveCharacter (5 : ZMod χ.conductor) - 1)
  else if χ.conductor = 71 then
    1 - χ.primitiveCharacter (7 : ZMod χ.conductor)
  else 1

def correctedLog (χ : Character) : ℂ :=
  ∑ j, χ j * (Real.log ‖(1 - stdAddChar j) * (1 + (stdAddChar j)^71 + (stdAddChar j)^142)‖ : ℂ)

private def correction {N : ℕ} [NeZero N] (m : ℕ) (F : ℂ → ℂ)
    (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ j, χ j * (Real.log ‖F (stdAddChar j ^ m)‖ : ℂ)

private def tripleFactor (z : ℂ) := 1 + z + z^2

private theorem triple_ne {z : ℂ} (h : z^7 = 1) : tripleFactor z ≠ 0 := by
  intro eq
  unfold tripleFactor at eq
  have cube : z^3 = 1 := by linear_combination (z-1)*eq
  have one : z = 1 := by
    have e : z^7 = (z^3)^2 * z := by ring
    rwa [e,cube,one_pow,one_mul] at h
  norm_num [one] at eq

private theorem split_log (χ : Character) :
    correctedLog χ = logSum χ + correction 71 tripleFactor χ := by
  rw [correctedLog, logSum, correction, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : j = 0
  · simp [hj, χ.map_zero' (by decide : 497 ≠ 1)]
  have h : 1 - stdAddChar j ≠ 0 := fun e => hj (injective_stdAddChar
    ((sub_eq_zero.mp e).symm.trans stdAddChar.map_zero_eq_one.symm))
  have full : stdAddChar j ^ 497 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      show ((497 : ℕ) : ZMod 497) = 0 by decide, zero_mul, AddChar.map_zero_eq_one]
  have ht := triple_ne (z := stdAddChar j ^ 71) (by rw [← pow_mul]; exact full)
  rw [show (stdAddChar j)^142 = ((stdAddChar j)^71)^2 by ring]
  unfold tripleFactor at *
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h)
    (norm_ne_zero_iff.mpr ht), Complex.ofReal_add, mul_add]

private theorem vanishing (χ : Character) (m : ℕ) (F : ℂ → ℂ) (u : (ZMod 497)ˣ)
    (hu : (m : ZMod 497) * u = m) (h : χ u ≠ 1) : correction m F χ = 0 := by
  have fixed (j : ZMod 497) : stdAddChar ((u : ZMod 497)*j) ^ m = stdAddChar j ^ m := by
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      nsmul_eq_mul, ← mul_assoc, hu]
  have eq : correction m F χ = χ u * correction m F χ := by
    rw [correction, mul_sum]
    apply Fintype.sum_equiv u.mulLeft.symm
    intro j
    generalize h' : u.mulLeft.symm j = k
    have hk := (u.mulLeft.symm_apply_eq.mp h')
    change j = (u : ZMod 497)*k at hk
    rw [hk, fixed, map_mul, mul_assoc]
  exact (mul_eq_zero.mp (show (χ u - 1) * correction m F χ = 0 by
    rw [sub_mul, one_mul, ← eq, sub_self])).resolve_left (sub_ne_zero.mpr h)

private theorem cast_sum {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    ∑ j, f j = ∑ n ∈ range N, f (n : ZMod N) := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    exact congrArg f (natCast_zmod_val j).symm

section Distribution
variable {d l : ℕ} [NeZero d] [NeZero l]

/-- Removal of the multiples of the other prime deletes one lift per residue. -/
private theorem count_lifts (cop : l.Coprime d) (f : ZMod d → ℂ) :
    (∑ n ∈ range (d*l), (f n - if l ∣ n then f n else 0)) = ((l : ℂ) - 1) * ∑ j, f j := by
  have perm : ∑ n ∈ range d, f ((l*n : ℕ) : ZMod d) = ∑ j, f j := by
    let u := unitOfCoprime l cop
    have eq := cast_sum (fun j : ZMod d => f (l*j))
    simp only [Nat.cast_mul]
    exact eq.symm.trans (Equiv.sum_comp u.mulLeft f)
  rw [sum_sub_distrib, multiples (d := d) (l := l) (fun n => f n), perm, sum_blocks]
  have val (k a : ℕ) : ((d*k+a : ℕ) : ZMod d) = a := by simp
  simp_rw [val]
  rw [← cast_sum, sum_const, card_range, nsmul_eq_mul]
  ring

private theorem induced (cop : l.Coprime d) (hl : l.Prime) (F : ℂ → ℂ)
    (ψ : DirichletCharacter ℂ d) :
    correction l F (changeLevel (dvd_mul_right d l) ψ) =
      ((l : ℂ)-1) * ∑ j, ψ j * (Real.log ‖F (stdAddChar j)‖ : ℂ) := by
  let f (j : ZMod d) := ψ j * (Real.log ‖F (stdAddChar j)‖ : ℂ)
  rw [correction, cast_sum]
  refine Eq.trans ?_ (count_lifts cop f)
  apply sum_congr rfl
  intro n _
  have phase : stdAddChar (n : ZMod (d*l)) ^ l = stdAddChar (n : ZMod d) := phase_pow d l n
  have val := induced_value hl ψ n
  rw [phase, val, sub_mul, ite_mul, zero_mul]

private theorem shifted (hd : d ≠ 1) (m b : ZMod d) (hb : m*b = 1) (F : ℂ → ℂ)
    (factor : ∀ j : ZMod d, 1 - stdAddChar (m*j) = (1-stdAddChar j)*F (stdAddChar j))
    (ψ : DirichletCharacter ℂ d) :
    (∑ j, ψ j * (Real.log ‖F (stdAddChar j)‖ : ℂ)) = (ψ b - 1) * logSum ψ := by
  let w (j : ZMod d) : ℂ := Real.log ‖1 - stdAddChar j‖
  have scaled (j : ZMod d) :
      ψ j * (Real.log ‖F (stdAddChar j)‖ : ℂ) = ψ j * w (m*j) - ψ j * w j := by
    by_cases hj : j = 0
    · simp [hj, ψ.map_zero' hd]
    have h : 1 - stdAddChar j ≠ 0 := fun e => hj (injective_stdAddChar
      ((sub_eq_zero.mp e).symm.trans stdAddChar.map_zero_eq_one.symm))
    have n : m*j ≠ 0 := by
      intro e
      apply hj
      rw [← one_mul j, ← hb, mul_right_comm, e, zero_mul]
    have h' : 1 - stdAddChar (m*j) ≠ 0 := fun e => n (injective_stdAddChar
      ((sub_eq_zero.mp e).symm.trans stdAddChar.map_zero_eq_one.symm))
    have nz := right_ne_zero_of_mul (factor j ▸ h' : (1-stdAddChar j)*F (stdAddChar j) ≠ 0)
    unfold w
    rw [factor, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h)
      (norm_ne_zero_iff.mpr nz), Complex.ofReal_add, mul_add, add_sub_cancel_left]
  have perm : ∑ j, ψ j * w (m*j) = ψ b * logSum ψ := by
    let u : (ZMod d)ˣ := ⟨b, m, (mul_comm b m).trans hb, hb⟩
    rw [logSum, mul_sum]
    symm
    apply Fintype.sum_equiv u.mulLeft
    intro j
    change ψ b * (ψ j * w j) = ψ (b*j) * w (m*(b*j))
    rw [← mul_assoc m, hb, one_mul, map_mul, mul_assoc]
  simp_rw [scaled]
  rw [sum_sub_distrib, perm, sub_mul, one_mul]
  rfl

end Distribution

private theorem seven {d : ℕ} [NeZero d] (div : d ∣ 497) (hd : d = 7)
    (ψ : DirichletCharacter ℂ d) :
    correction 71 tripleFactor (changeLevel div ψ) = 70 * (ψ 5 - 1) * logSum ψ := by
  subst d
  have fac (j : ZMod 7) : 1 - stdAddChar (3*j) = (1-stdAddChar j)*tripleFactor (stdAddChar j) := by
    rw [show 3*j = j+j+j by ring, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, tripleFactor]
    ring
  have eq := induced (by decide : Nat.Coprime 71 7) (by decide) tripleFactor ψ
  rw [shifted (by decide) _ 5 (by decide) _ fac, ← mul_assoc] at eq
  norm_num at eq
  exact eq

private theorem ordinary {d : ℕ} [NeZero d] (div : d ∣ 497) (hn : d ≠ 1)
    (ψ : DirichletCharacter ℂ d) :
    logSum (changeLevel div ψ) =
      (if d = 7 then 1 - ψ 71 else if d = 71 then 1 - ψ 7 else 1) * logSum ψ := by
  have h : ∀ k : Fin 498, k.val ∣ 497 → k.val ≠ 1 →
      k.val = 7 ∨ k.val = 71 ∨ k.val = 497 := by decide +kernel
  have le := Nat.le_of_dvd (by decide : 0 < 497) div
  obtain hd|hd|hd := h ⟨d,by omega⟩ div hn <;> change d = _ at hd <;> subst d
  · simpa using change_level (l := 71) (by decide : 7 ≠ 1) (by decide) ψ
  · simpa using change_level (l := 7) (by decide : 71 ≠ 1) (by decide) ψ
  · simp

/-- Only characters of conductor seven receive the extra logarithm. -/
theorem full_eq (χ : Character) (hn : χ ≠ 1) :
    correctedLog χ = extra χ * primitiveLog χ := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h1 := fun eq => hn (eq_one_iff_conductor_eq_one.mpr eq)
  have ordinary_eq := ordinary χ.conductor_dvd_level h1 χ.primitiveCharacter
  rw [χ.changeLevel_primitiveCharacter] at ordinary_eq
  have van7 (h : χ.conductor ≠ 7) : correction 71 tripleFactor χ = 0 := by
    apply vanishing χ _ _ ⟨78, 274, by decide, by decide⟩ (by decide)
    intro hc
    exact ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp
      ((Variable497Parity.small_conductors χ).1.mpr hc)).elim h1 h
  rw [split_log, ordinary_eq, extra, primitiveLog]
  by_cases h : χ.conductor = 7
  · have eq := seven χ.conductor_dvd_level h χ.primitiveCharacter
    rw [χ.changeLevel_primitiveCharacter] at eq
    rw [eq, ite_eq_left h, ite_eq_left h, add_mul]
  rw [van7 h, add_zero, ite_eq_right h, ite_eq_right h]

#print axioms full_eq

end
end Proofs.Beal.Variable497Correction
