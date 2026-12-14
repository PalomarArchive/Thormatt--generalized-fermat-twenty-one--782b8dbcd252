module

public import Proofs.Beal.Variable221Parity
import all Proofs.Beal.Variable221Parity
import all Proofs.Beal.SeventeenLogDistribution
import Mathlib.Tactic

/-! # Corrected logarithms at conductor 221

At conductor 13, doubling the exponent gives a factor from each of the 16
lifts. At conductor 17, tripling gives a factor from each of the 12 lifts.
Both corrections vanish on primitive characters of conductor 221.
-/

@[expose] public section
namespace Proofs.Beal.Variable221Correction

open Finset DirichletCharacter ZMod
open Variable221Zeta (Character)
open Variable221Parity (primitiveLog)
open SeventeenLogDistribution
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

def extra (χ : Character) : ℂ :=
  if χ.conductor = 13 then
    1 - χ.primitiveCharacter (17 : ZMod χ.conductor) + 16 * (χ.primitiveCharacter (7 : ZMod χ.conductor) - 1)
  else if χ.conductor = 17 then
    1 - χ.primitiveCharacter (13 : ZMod χ.conductor) + 12 * (χ.primitiveCharacter (6 : ZMod χ.conductor) - 1)
  else 1

def correctedLog (χ : Character) : ℂ :=
  ∑ j, χ j * (Real.log ‖(1 - stdAddChar j) * (1 + (stdAddChar j)^13 + (stdAddChar j)^26) *
    (1 + (stdAddChar j)^17)‖ : ℂ)

private def correction {N : ℕ} [NeZero N] (m : ℕ) (F : ℂ → ℂ)
    (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ j, χ j * (Real.log ‖F (stdAddChar j ^ m)‖ : ℂ)

private def doubleFactor (z : ℂ) := 1 + z
private def tripleFactor (z : ℂ) := 1 + z + z^2

private theorem triple_ne {z : ℂ} (h : z^17 = 1) : tripleFactor z ≠ 0 := by
  intro eq
  unfold tripleFactor at eq
  have cube : z^3 = 1 := by linear_combination (z-1)*eq
  have one : z = 1 := by
    calc
      z = z^17 * z := by rw [h, one_mul]
      _ = (z^3)^6 := by ring
      _ = 1 := by rw [cube, one_pow]
  norm_num [one] at eq

private theorem double_ne {z : ℂ} (h : z^13 = 1) : doubleFactor z ≠ 0 := by
  intro eq
  unfold doubleFactor at eq
  rw [show z = -1 by linear_combination eq] at h
  norm_num at h

private theorem split_log (χ : Character) :
    correctedLog χ = logSum χ + correction 13 tripleFactor χ + correction 17 doubleFactor χ := by
  rw [correctedLog, logSum, correction, correction, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : j = 0
  · simp [hj, χ.map_zero' (by decide : 221 ≠ 1)]
  have h : 1 - stdAddChar j ≠ 0 := fun e => hj (injective_stdAddChar
    ((sub_eq_zero.mp e).symm.trans stdAddChar.map_zero_eq_one.symm))
  have full : stdAddChar j ^ 221 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      show ((221 : ℕ) : ZMod 221) = 0 by decide, zero_mul, AddChar.map_zero_eq_one]
  have ht := triple_ne (z := stdAddChar j ^ 13) (by rw [← pow_mul]; exact full)
  have hd := double_ne (z := stdAddChar j ^ 17) (by rw [← pow_mul]; exact full)
  rw [show (stdAddChar j)^26 = ((stdAddChar j)^13)^2 by ring]
  unfold tripleFactor at *
  unfold doubleFactor at *
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (mul_ne_zero h ht))
    (norm_ne_zero_iff.mpr hd), norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h)
    (norm_ne_zero_iff.mpr ht), Complex.ofReal_add, Complex.ofReal_add, mul_add, mul_add]

private theorem vanishing (χ : Character) (m : ℕ) (F : ℂ → ℂ) (u : (ZMod 221)ˣ)
    (hu : (m : ZMod 221) * u = m) (h : χ u ≠ 1) : correction m F χ = 0 := by
  have fixed (j : ZMod 221) : stdAddChar ((u : ZMod 221)*j) ^ m = stdAddChar j ^ m := by
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      nsmul_eq_mul, ← mul_assoc, hu]
  have eq : correction m F χ = χ u * correction m F χ := by
    rw [correction, mul_sum]
    apply Fintype.sum_equiv u.mulLeft.symm
    intro j
    generalize h' : u.mulLeft.symm j = k
    have hk := (u.mulLeft.symm_apply_eq.mp h')
    change j = (u : ZMod 221)*k at hk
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

private theorem thirteen {d : ℕ} [NeZero d] (div : d ∣ 221) (hd : d = 13)
    (ψ : DirichletCharacter ℂ d) :
    correction 17 doubleFactor (changeLevel div ψ) = 16 * (ψ 7 - 1) * logSum ψ := by
  subst d
  have fac (j : ZMod 13) : 1 - stdAddChar (2*j) = (1-stdAddChar j)*doubleFactor (stdAddChar j) := by
    rw [two_mul, AddChar.map_add_eq_mul, doubleFactor]
    ring
  have eq := induced (by decide : Nat.Coprime 17 13) (by decide) doubleFactor ψ
  rw [shifted (by decide) _ 7 (by decide) _ fac, ← mul_assoc] at eq
  norm_num at eq
  exact eq

private theorem seventeen {d : ℕ} [NeZero d] (div : d ∣ 221) (hd : d = 17)
    (ψ : DirichletCharacter ℂ d) :
    correction 13 tripleFactor (changeLevel div ψ) = 12 * (ψ 6 - 1) * logSum ψ := by
  subst d
  have fac (j : ZMod 17) : 1 - stdAddChar (3*j) = (1-stdAddChar j)*tripleFactor (stdAddChar j) := by
    rw [show 3*j = j+j+j by ring, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, tripleFactor]
    ring
  have eq := induced (by decide : Nat.Coprime 13 17) (by decide) tripleFactor ψ
  rw [shifted (by decide) _ 6 (by decide) _ fac, ← mul_assoc] at eq
  norm_num at eq
  exact eq

private theorem ordinary {d : ℕ} [NeZero d] (div : d ∣ 221) (hn : d ≠ 1)
    (ψ : DirichletCharacter ℂ d) :
    logSum (changeLevel div ψ) =
      (if d = 13 then 1 - ψ 17 else if d = 17 then 1 - ψ 13 else 1) * logSum ψ := by
  have h : ∀ k : Fin 222, k.val ∣ 221 → k.val ≠ 1 →
      k.val = 13 ∨ k.val = 17 ∨ k.val = 221 := by decide +kernel
  have le := Nat.le_of_dvd (by decide : 0 < 221) div
  obtain hd|hd|hd := h ⟨d,by omega⟩ div hn <;> change d = _ at hd <;> subst d
  · simpa using change_level (l := 17) (by decide : 13 ≠ 1) (by decide) ψ
  · simpa using change_level (l := 13) (by decide : 17 ≠ 1) (by decide) ψ
  · simp

/-- Each proper conductor receives its own correction, while at conductor
221 the two extra logarithms cancel separately by symmetry. -/
theorem full_eq (χ : Character) (hn : χ ≠ 1) :
    correctedLog χ = extra χ * primitiveLog χ := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h1 := fun eq => hn (eq_one_iff_conductor_eq_one.mpr eq)
  have ordinary_eq := ordinary χ.conductor_dvd_level h1 χ.primitiveCharacter
  rw [χ.changeLevel_primitiveCharacter] at ordinary_eq
  have van13 (h : χ.conductor ≠ 13) : correction 17 doubleFactor χ = 0 := by
    apply vanishing χ _ _ ⟨105, 40, by decide, by decide⟩ (by decide)
    intro hc
    exact ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp
      ((Variable221Parity.small_conductors χ).1.mpr hc)).elim h1 h
  have van17 (h : χ.conductor ≠ 17) : correction 13 tripleFactor χ = 0 := by
    apply vanishing χ _ _ ⟨137, 171, by decide, by decide⟩ (by decide)
    intro hc
    exact ((Nat.dvd_prime (by decide : Nat.Prime 17)).mp
      ((Variable221Parity.small_conductors χ).2.mpr hc)).elim h1 h
  rw [split_log, ordinary_eq, extra, primitiveLog]
  by_cases h : χ.conductor = 13
  · have eq := thirteen χ.conductor_dvd_level h χ.primitiveCharacter
    rw [χ.changeLevel_primitiveCharacter] at eq
    rw [eq, van17 (by omega), ite_eq_left h, ite_eq_left h, add_zero, add_mul]
  rw [van13 h, add_zero, ite_eq_right h, ite_eq_right h]
  by_cases h' : χ.conductor = 17
  · have eq := seventeen χ.conductor_dvd_level h' χ.primitiveCharacter
    rw [χ.changeLevel_primitiveCharacter] at eq
    rw [eq, ite_eq_left h', ite_eq_left h', add_mul]
  rw [van17 h', add_zero, ite_eq_right h', ite_eq_right h']

#print axioms full_eq

end
end Proofs.Beal.Variable221Correction
