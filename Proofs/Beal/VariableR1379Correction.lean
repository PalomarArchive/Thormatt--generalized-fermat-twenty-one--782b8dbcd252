module

public import Proofs.Beal.VariableR1379Parity
import all Proofs.Beal.VariableR1379Parity
import all Proofs.Beal.SeventeenLogDistribution
import Mathlib.Tactic

/-! # Correction factors at the proper conductors of the full character group

Doubling in the 197th roots contributes six copies of a shifted log sum.
Tripling in the 7th roots contributes 196 copies.
-/

@[expose] public section
namespace Proofs.Beal.VariableR1379Correction
open Finset DirichletCharacter ZMod
open VariableR1379Zeta (Character)
open VariableR1379Parity (primitiveLog small_conductors)
open SeventeenLogDistribution
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 1250000

def extra (χ : Character) : ℂ :=
  if χ.conductor = 7 then
    1 - χ.primitiveCharacter (197 : ZMod χ.conductor) +
      196 * (χ.primitiveCharacter (5 : ZMod χ.conductor) - 1)
  else if χ.conductor = 197 then
    1 - χ.primitiveCharacter (7 : ZMod χ.conductor) +
      6 * (χ.primitiveCharacter (99 : ZMod χ.conductor) - 1)
  else 1

def correctedLog (χ : Character) : ℂ :=
  ∑ j, χ j * (Real.log ‖(1 - stdAddChar j) * (1 + (stdAddChar j)^7) *
    (1 + (stdAddChar j)^197 + (stdAddChar j)^394)‖ : ℂ)

private def correction {N : ℕ} [NeZero N] (m : ℕ) (F : ℂ → ℂ)
    (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ j, χ j * (Real.log ‖F (stdAddChar j ^ m)‖ : ℂ)

private def doubleFactor (z : ℂ) := 1 + z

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
    correctedLog χ = logSum χ + correction 7 doubleFactor χ +
      correction 197 tripleFactor χ := by
  rw [correctedLog, logSum, correction, correction, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : j = 0
  · simp [hj, χ.map_zero' (by decide : 1379 ≠ 1)]
  have h : 1 - stdAddChar j ≠ 0 := fun e => hj (injective_stdAddChar
    ((sub_eq_zero.mp e).symm.trans stdAddChar.map_zero_eq_one.symm))
  have full : stdAddChar j ^ 1379 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      show ((1379 : ℕ) : ZMod 1379) = 0 by decide, zero_mul, AddChar.map_zero_eq_one]
  have ht := triple_ne (z := stdAddChar j ^ 197) (by rw [← pow_mul]; exact full)
  have hd : 1 + stdAddChar j ^ 7 ≠ 0 := by
    intro hz
    have r : (stdAddChar j ^ 7)^197 = 1 := by rw [← pow_mul]; exact full
    rw [show stdAddChar j ^ 7 = -1 by linear_combination hz] at r
    norm_num at r
  rw [show (stdAddChar j)^394 = ((stdAddChar j)^197)^2 by ring]
  unfold tripleFactor at *
  unfold doubleFactor
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (mul_ne_zero h hd))
    (norm_ne_zero_iff.mpr ht), norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr h) (norm_ne_zero_iff.mpr hd),
    Complex.ofReal_add, Complex.ofReal_add, mul_add, mul_add]

private theorem vanishing (χ : DirichletCharacter ℂ 1379) (m : ℕ) (F : ℂ → ℂ) (u : (ZMod 1379)ˣ)
    (hu : (m : ZMod 1379) * u = m) (h : χ u ≠ 1) : correction m F χ = 0 := by
  have fixed (j : ZMod 1379) : stdAddChar ((u : ZMod 1379)*j) ^ m = stdAddChar j ^ m := by
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      nsmul_eq_mul, ← mul_assoc, hu]
  have eq : correction m F χ = χ u * correction m F χ := by
    rw [correction, mul_sum]
    apply Fintype.sum_equiv u.mulLeft.symm
    intro j
    generalize h' : u.mulLeft.symm j = k
    have hk := (u.mulLeft.symm_apply_eq.mp h')
    change j = (u : ZMod 1379)*k at hk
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

private theorem at7 {d : ℕ} [NeZero d] (div : d ∣ 1379) (hd : d = 7)
    (ψ : DirichletCharacter ℂ d) :
    correction 197 tripleFactor (changeLevel div ψ) = 196 * (ψ 5 - 1) * logSum ψ := by
  subst d
  have fac (j : ZMod 7) : 1 - stdAddChar (3*j) = (1-stdAddChar j)*tripleFactor (stdAddChar j) := by
    rw [show 3*j = j+j+j by ring, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, tripleFactor]
    ring
  have eq := induced (by decide : Nat.Coprime 197 7) (by decide) tripleFactor ψ
  rw [shifted (by decide) _ 5 (by decide) _ fac, ← mul_assoc] at eq
  norm_num at eq
  exact eq

private theorem at197 {d : ℕ} [NeZero d] (div : d ∣ 1379) (hd : d = 197)
    (ψ : DirichletCharacter ℂ d) :
    correction 7 doubleFactor (changeLevel div ψ) = 6 * (ψ 99 - 1) * logSum ψ := by
  subst d
  have fac (j : ZMod 197) : 1 - stdAddChar (2*j) = (1-stdAddChar j)*doubleFactor (stdAddChar j) := by
    rw [two_mul, AddChar.map_add_eq_mul, doubleFactor]
    ring
  have eq := induced (by decide : Nat.Coprime 7 197) (by decide) doubleFactor ψ
  rw [shifted (by decide) _ 99 (by decide) _ fac, ← mul_assoc] at eq
  norm_num at eq
  exact eq

private theorem ordinary {d : ℕ} [NeZero d] (div : d ∣ 1379) (hn : d ≠ 1)
    (ψ : DirichletCharacter ℂ d) :
    logSum (changeLevel div ψ) =
      (if d = 7 then 1 - ψ 197 else if d = 197 then 1 - ψ 7 else 1) * logSum ψ := by
  have h : ∀ k : Fin 1380, k.val ∣ 1379 → k.val ≠ 1 →
      k.val = 7 ∨ k.val = 197 ∨ k.val = 1379 := by decide +kernel
  have le := Nat.le_of_dvd (by decide : 0 < 1379) div
  obtain hd|hd|hd := h ⟨d,by omega⟩ div hn <;> change d = _ at hd <;> subst d
  · simpa using change_level (l := 197) (by decide : 7 ≠ 1) (by decide) ψ
  · simpa using change_level (l := 7) (by decide : 197 ≠ 1) (by decide) ψ
  · simp

theorem full_eq (χ : Character) (hn : χ ≠ 1) :
    correctedLog χ = extra χ * primitiveLog χ := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h1 := fun eq => hn (eq_one_iff_conductor_eq_one.mpr eq)
  have baseEq := ordinary χ.conductor_dvd_level h1 χ.primitiveCharacter
  rw [χ.changeLevel_primitiveCharacter] at baseEq
  have van7 (h : χ.conductor ≠ 7) : correction 197 tripleFactor χ = 0 := by
    apply vanishing χ _ _ ⟨1184, 99, by decide, by decide⟩ (by decide)
    intro hc
    exact ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp
      ((small_conductors χ).1.mpr hc)).elim h1 h
  have van197 (h : χ.conductor ≠ 197) : correction 7 doubleFactor χ = 0 := by
    apply vanishing χ _ _ ⟨395, 789, by decide, by decide⟩ (by decide)
    intro hc
    exact ((Nat.dvd_prime (by decide : Nat.Prime 197)).mp
      ((small_conductors χ).2.mpr hc)).elim h1 h
  rw [split_log, baseEq, extra, primitiveLog]
  by_cases h : χ.conductor = 7
  · have eq := at7 χ.conductor_dvd_level h χ.primitiveCharacter
    rw [χ.changeLevel_primitiveCharacter] at eq
    rw [eq, van197 (by omega), ite_eq_left h, ite_eq_left h]
    ring
  rw [van7 h, add_zero, ite_eq_right h, ite_eq_right h]
  by_cases h' : χ.conductor = 197
  · have eq := at197 χ.conductor_dvd_level h' χ.primitiveCharacter
    rw [χ.changeLevel_primitiveCharacter] at eq
    rw [eq, ite_eq_left h', ite_eq_left h', add_mul]
  rw [van197 h', add_zero, ite_eq_right h', ite_eq_right h']

#print axioms full_eq
end
end Proofs.Beal.VariableR1379Correction
