module

public import Proofs.Beal.Variable755Parity
public import Proofs.Beal.Variable755Correction
import all Proofs.Beal.SeventeenLogDistribution
import Mathlib.Tactic

/-! # Correction factors at the proper conductors of the tame characters

Doubling in the 151st roots contributes four copies of a shifted log sum.
The 5th roots contribute six after accounting for the Sylow index.
-/

@[expose] public section
namespace Proofs.Beal.Variable755LogValues
open Finset DirichletCharacter ZMod
open Variable755Field Variable755Correction
open Variable755Parity (primitiveLog small_conductors)
open SeventeenLogDistribution
open scoped Classical
noncomputable section
set_option maxRecDepth 7500
set_option maxHeartbeats 1250000

def extra (χ : Character) : ℂ :=
  if χ.1.conductor = 5 then
    1 - χ.1.primitiveCharacter (151 : ZMod χ.1.conductor) +
      6 * (χ.1.primitiveCharacter (3 : ZMod χ.1.conductor) - 1)
  else if χ.1.conductor = 151 then
    1 - χ.1.primitiveCharacter (5 : ZMod χ.1.conductor) +
      4 * (χ.1.primitiveCharacter (76 : ZMod χ.1.conductor) - 1)
  else 1

private def correction {N : ℕ} [NeZero N] (m : ℕ) (F : ℂ → ℂ)
    (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ j, χ j * (Real.log ‖F (stdAddChar j ^ m)‖ : ℂ)

private def doubleFactor (z : ℂ) := 1 + z

private theorem split_log (χ : Character) :
    correctedLog χ = logSum χ.1 + correction 5 doubleFactor χ.1 +
      correction 151 doubleFactor χ.1 / 25 := by
  rw [correctedLog,logSum,correction,correction,Finset.sum_div,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold doubleFactor
  ring

private theorem vanishing (χ : DirichletCharacter ℂ 755) (m : ℕ) (F : ℂ → ℂ) (u : (ZMod 755)ˣ)
    (hu : (m : ZMod 755) * u = m) (h : χ u ≠ 1) : correction m F χ = 0 := by
  have fixed (j : ZMod 755) : stdAddChar ((u : ZMod 755)*j) ^ m = stdAddChar j ^ m := by
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      nsmul_eq_mul, ← mul_assoc, hu]
  have eq : correction m F χ = χ u * correction m F χ := by
    rw [correction, mul_sum]
    apply Fintype.sum_equiv u.mulLeft.symm
    intro j
    generalize h' : u.mulLeft.symm j = k
    have hk := (u.mulLeft.symm_apply_eq.mp h')
    change j = (u : ZMod 755)*k at hk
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

private theorem at5 {d : ℕ} [NeZero d] (div : d ∣ 755) (hd : d = 5)
    (ψ : DirichletCharacter ℂ d) :
    correction 151 doubleFactor (changeLevel div ψ) = 150 * (ψ 3 - 1) * logSum ψ := by
  subst d
  have fac (j : ZMod 5) : 1 - stdAddChar (2*j) = (1-stdAddChar j)*doubleFactor (stdAddChar j) := by
    rw [two_mul, AddChar.map_add_eq_mul, doubleFactor]
    ring
  have eq := induced (by decide : Nat.Coprime 151 5) (by decide) doubleFactor ψ
  rw [shifted (by decide) _ 3 (by decide) _ fac, ← mul_assoc] at eq
  norm_num at eq
  exact eq

private theorem at151 {d : ℕ} [NeZero d] (div : d ∣ 755) (hd : d = 151)
    (ψ : DirichletCharacter ℂ d) :
    correction 5 doubleFactor (changeLevel div ψ) = 4 * (ψ 76 - 1) * logSum ψ := by
  subst d
  have fac (j : ZMod 151) : 1 - stdAddChar (2*j) = (1-stdAddChar j)*doubleFactor (stdAddChar j) := by
    rw [two_mul, AddChar.map_add_eq_mul, doubleFactor]
    ring
  have eq := induced (by decide : Nat.Coprime 5 151) (by decide) doubleFactor ψ
  rw [shifted (by decide) _ 76 (by decide) _ fac, ← mul_assoc] at eq
  norm_num at eq
  exact eq

private theorem ordinary {d : ℕ} [NeZero d] (div : d ∣ 755) (hn : d ≠ 1)
    (ψ : DirichletCharacter ℂ d) :
    logSum (changeLevel div ψ) =
      (if d = 5 then 1 - ψ 151 else if d = 151 then 1 - ψ 5 else 1) * logSum ψ := by
  have h : ∀ k : Fin 756, k.val ∣ 755 → k.val ≠ 1 →
      k.val = 5 ∨ k.val = 151 ∨ k.val = 755 := by decide +kernel
  have le := Nat.le_of_dvd (by decide : 0 < 755) div
  obtain hd|hd|hd := h ⟨d,by omega⟩ div hn <;> change d = _ at hd <;> subst d
  · simpa using change_level (l := 151) (by decide : 5 ≠ 1) (by decide) ψ
  · simpa using change_level (l := 5) (by decide : 151 ≠ 1) (by decide) ψ
  · simp

theorem full_eq (χ : Character) (hn : χ.1 ≠ 1) :
    correctedLog χ = extra χ * primitiveLog χ := by
  let : NeZero χ.1.conductor := ⟨χ.1.conductor_ne_zero⟩
  have h1 := fun eq => hn (eq_one_iff_conductor_eq_one.mpr eq)
  have baseEq := ordinary χ.1.conductor_dvd_level h1 χ.1.primitiveCharacter
  rw [χ.1.changeLevel_primitiveCharacter] at baseEq
  have van5 (h : χ.1.conductor ≠ 5) : correction 151 doubleFactor χ.1 = 0 := by
    apply vanishing χ.1 _ _ ⟨6, 126, by decide, by decide⟩ (by decide)
    intro hc
    exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp
      ((small_conductors χ).1.mpr hc)).elim h1 h
  have van151 (h : χ.1.conductor ≠ 151) : correction 5 doubleFactor χ.1 = 0 := by
    apply vanishing χ.1 _ _ ⟨152, 303, by decide, by decide⟩ (by decide)
    intro hc
    exact ((Nat.dvd_prime (by decide : Nat.Prime 151)).mp
      ((small_conductors χ).2.mpr hc)).elim h1 h
  rw [split_log, baseEq, extra, primitiveLog]
  by_cases h : χ.1.conductor = 5
  · have eq := at5 χ.1.conductor_dvd_level h χ.1.primitiveCharacter
    rw [χ.1.changeLevel_primitiveCharacter] at eq
    rw [eq, van151 (by omega), ite_eq_left h, ite_eq_left h]
    ring
  rw [van5 h, zero_div, add_zero, ite_eq_right h, ite_eq_right h]
  by_cases h' : χ.1.conductor = 151
  · have eq := at151 χ.1.conductor_dvd_level h' χ.1.primitiveCharacter
    rw [χ.1.changeLevel_primitiveCharacter] at eq
    rw [eq, ite_eq_left h', ite_eq_left h', add_mul]
  rw [van151 h', add_zero, ite_eq_right h', ite_eq_right h']

#print axioms full_eq
end
end Proofs.Beal.Variable755LogValues
