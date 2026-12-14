module

public import Proofs.Beal.FortyOneParity
import all Proofs.Beal.FortyOneParity
import all Proofs.Beal.SeventeenLogDistribution
import Mathlib.Tactic

/-! # The corrected even logarithms for conductor 287

The ordinary logarithm misses the two nontrivial even characters of conductor
seven because 41 acts by inversion there. The extra factor 1 + w^41 restores
these two Fourier coefficients and leaves all other coefficients unchanged.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneCorrection

open Finset DirichletCharacter ZMod
open FortyOneZeta (Character)
open FortyOneParity (primitiveLog)
open SeventeenLogDistribution
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

def extra (χ : Character) : ℂ :=
  if χ.conductor = 7 then (40 : ℂ) * (χ.primitiveCharacter (4 : ZMod χ.conductor) - 1)
  else if χ.conductor = 41 then 1 - χ.primitiveCharacter (7 : ZMod χ.conductor) else 1

def correctedLog (χ : Character) : ℂ :=
  ∑ j, χ j * (Real.log ‖(1 - stdAddChar j) * (1 + (stdAddChar j)^41)‖ : ℂ)

private def correction (χ : Character) : ℂ :=
  ∑ j, χ j * (Real.log ‖1 + (stdAddChar j)^41‖ : ℂ)

private theorem one_plus_ne {z : ℂ} (hz : z^7 = 1) : 1 + z ≠ 0 := by
  intro h
  rw [show z = -1 by linear_combination h] at hz
  norm_num at hz

private theorem add_char_pow (j : ZMod 287) : (stdAddChar j ^ 41) ^ 7 = 1 := by
  rw [← pow_mul, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    show ((41*7 : ℕ) : ZMod 287) = 0 by decide, zero_mul, AddChar.map_zero_eq_one]

private theorem split_log (χ : Character) : correctedLog χ = logSum χ + correction χ := by
  rw [correctedLog, logSum, correction, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : j = 0
  · simp [hj, χ.map_zero' (by decide : 287 ≠ 1)]
  have h : 1 - stdAddChar j ≠ 0 := fun e => hj (injective_stdAddChar
    ((sub_eq_zero.mp e).symm.trans stdAddChar.map_zero_eq_one.symm))
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h)
    (norm_ne_zero_iff.mpr (one_plus_ne (add_char_pow j))), Complex.ofReal_add, mul_add]

private theorem vanishing (χ : Character) (h : χ 253 ≠ 1) : correction χ = 0 := by
  let u : (ZMod 287)ˣ := ⟨253, 211, by decide, by decide⟩
  have fixed (j : ZMod 287) : stdAddChar (253*j) ^ 41 = stdAddChar j ^ 41 := by
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      nsmul_eq_mul, ← mul_assoc, show ((41 : ℕ) : ZMod 287) * 253 = 41 by decide]
    rfl
  have eq : correction χ = χ 253 * correction χ := by
    rw [correction, mul_sum]
    apply Fintype.sum_equiv u.mulLeft.symm
    intro j
    generalize h' : u.mulLeft.symm j = k
    have hk := (u.mulLeft.symm_apply_eq.mp h')
    change j = 253*k at hk
    rw [hk, fixed, map_mul, mul_assoc]
  exact (mul_eq_zero.mp (show (χ 253 - 1) * correction χ = 0 by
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

/-- Each residue modulo seven has 41 lifts, exactly one of which is a
multiple of 41. -/
private theorem count_lifts (f : ZMod 7 → ℂ) :
    (∑ n ∈ range (7*41), (f n - if 41 ∣ n then f n else 0)) = 40 * ∑ j, f j := by
  have perm : ∑ n ∈ range 7, f ((41*n : ℕ) : ZMod 7) = ∑ j, f j := by
    let u : (ZMod 7)ˣ := ⟨41, 41, by decide, by decide⟩
    have eq := cast_sum (fun j : ZMod 7 => f (41*j))
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    exact eq.symm.trans (Equiv.sum_comp u.mulLeft f)
  rw [sum_sub_distrib, multiples (d := 7) (l := 41) (fun n => f n), perm, sum_blocks]
  have val (k a : ℕ) : ((7*k+a : ℕ) : ZMod 7) = a := by
    rw [Nat.cast_add, Nat.cast_mul, show ((7:ℕ):ZMod 7) = 0 by decide, zero_mul, zero_add]
  simp_rw [val]
  rw [← cast_sum, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

private theorem induced (ψ : DirichletCharacter ℂ 7) :
    correction (changeLevel (by decide : 7 ∣ 287) ψ) =
      40 * ∑ j, ψ j * (Real.log ‖1 + stdAddChar j‖ : ℂ) := by
  let f (j : ZMod 7) := ψ j * (Real.log ‖1 + stdAddChar j‖ : ℂ)
  rw [correction, cast_sum]
  refine Eq.trans ?_ (count_lifts f)
  apply sum_congr rfl
  intro n _
  have phase : stdAddChar (n : ZMod 287) ^ 41 = stdAddChar (n : ZMod 7) := phase_pow 7 41 n
  have val := induced_value (by decide : Nat.Prime 41) ψ n
  rw [phase, val, sub_mul, ite_mul, zero_mul]

private theorem seven_sum (ψ : DirichletCharacter ℂ 7) :
    (∑ j, ψ j * (Real.log ‖1 + stdAddChar j‖ : ℂ)) = (ψ 4 - 1) * logSum ψ := by
  let w (j : ZMod 7) : ℂ := Real.log ‖1 - stdAddChar j‖
  have dbl (j : ZMod 7) :
      ψ j * (Real.log ‖1 + stdAddChar j‖ : ℂ) = ψ j * w (2*j) - ψ j * w j := by
    by_cases hj : j = 0
    · simp [hj, ψ.map_zero' (by decide : 7 ≠ 1)]
    have h : 1 - stdAddChar j ≠ 0 := fun e => hj (injective_stdAddChar
      ((sub_eq_zero.mp e).symm.trans stdAddChar.map_zero_eq_one.symm))
    have hp : stdAddChar j ^ 7 = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, show ((7:ℕ):ZMod 7) = 0 by decide,
        zero_mul, AddChar.map_zero_eq_one]
    have fac : 1 - stdAddChar (2*j) = (1-stdAddChar j)*(1+stdAddChar j) := by
      rw [two_mul, AddChar.map_add_eq_mul]
      ring
    unfold w
    rw [fac, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h)
      (norm_ne_zero_iff.mpr (one_plus_ne hp)), Complex.ofReal_add, mul_add, add_sub_cancel_left]
  have shifted : ∑ j, ψ j * w (2*j) = ψ 4 * logSum ψ := by
    let u : (ZMod 7)ˣ := ⟨4, 2, by decide, by decide⟩
    rw [logSum, mul_sum]
    symm
    apply Fintype.sum_equiv u.mulLeft
    intro j
    change ψ 4 * (ψ j * w j) = ψ (4*j) * w (2*(4*j))
    rw [← mul_assoc (2 : ZMod 7), show (2:ZMod 7)*4 = 1 by decide,
      one_mul, map_mul, mul_assoc]
  simp_rw [dbl]
  rw [sum_sub_distrib, shifted, sub_mul, one_mul]
  rfl

private theorem seven {d : ℕ} [NeZero d] (div : d ∣ 287) (hd : d = 7)
    (ψ : DirichletCharacter ℂ d) :
    correction (changeLevel div ψ) = 40 * (ψ 4 - 1) * logSum ψ := by
  subst d
  rw [induced, seven_sum, mul_assoc]

private theorem ordinary {d : ℕ} [NeZero d] (div : d ∣ 287) (hn : d ≠ 1)
    (ψ : DirichletCharacter ℂ d) (he : ψ.Even) :
    logSum (changeLevel div ψ) =
      (if d = 7 then 0 else if d = 41 then 1 - ψ 7 else 1) * logSum ψ := by
  have h : ∀ k : Fin 288, k.val ∣ 287 → k.val ≠ 1 →
      k.val = 7 ∨ k.val = 41 ∨ k.val = 287 := by decide +kernel
  have le := Nat.le_of_dvd (by decide : 0 < 287) div
  obtain hd|hd|hd := h ⟨d,by omega⟩ div hn <;> change d = _ at hd <;> subst d
  · have trivial : ψ ((41:ℕ) : ZMod 7) = 1 := by
      rw [show ((41:ℕ) : ZMod 7) = -1 by decide]
      exact he
    simpa only [trivial, sub_self, ite_true] using
      change_level (l := 41) (by decide : 7 ≠ 1) (by decide) ψ
  · simpa using change_level (l := 7) (by decide : 41 ≠ 1) (by decide) ψ
  · simp

/-- The extra logarithm contributes 40(χ(4) − 1) at conductor seven, since
4 is the inverse of 2. At all larger conductors it vanishes by symmetry. -/
theorem full_eq (χ : Character) (hn : χ ≠ 1) (he : χ.Even) :
    correctedLog χ = extra χ * primitiveLog χ := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h1 := fun eq => hn (eq_one_iff_conductor_eq_one.mpr eq)
  have hp : χ.primitiveCharacter.Even :=
    (FortyOneParity.primitive_sign χ).trans he
  have ordinary_eq := ordinary χ.conductor_dvd_level h1 χ.primitiveCharacter hp
  rw [χ.changeLevel_primitiveCharacter] at ordinary_eq
  rw [split_log, ordinary_eq, extra, primitiveLog]
  by_cases h : χ.conductor = 7
  · have eq := seven χ.conductor_dvd_level h χ.primitiveCharacter
    rw [χ.changeLevel_primitiveCharacter] at eq
    rw [eq, ite_eq_left h, ite_eq_left h, zero_mul, zero_add]
  · have hχ : χ 253 ≠ 1 := by
      intro hc
      exact ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp
        ((FortyOneParity.small_conductors χ).1.mpr hc)).elim h1 h
    rw [vanishing χ hχ, add_zero, ite_eq_right h, ite_eq_right h]

#print axioms full_eq

end
end Proofs.Beal.FortyOneCorrection
