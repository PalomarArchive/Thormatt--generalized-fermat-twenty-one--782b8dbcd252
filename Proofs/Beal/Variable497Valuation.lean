module

public import Proofs.Beal.Variable497Reality
public import Proofs.Beal.Variable497Specialize
import Mathlib.Tactic

/-! # The divisibility consequence of the specialized class identity

The odd denominator has 71-adic order 207. Squaring the normalized
class equation would make the left side vanish modulo 71^415 if
71 divided the class number. The right side is checked separately.
-/

@[expose] public section
namespace Proofs.Beal.Variable497Valuation
open Polynomial Variable497Bernoulli Variable497Pair Variable497Specialize
open Variable497Parity (characterRoot root_order)
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024

private theorem killed {h : ℕ} (hd : 71 ∣ h) :
    (2450 * (den:A) * 2^210 * (h:A))^2 = 0 := by
  have dv : M ∣ (2450 * den * 2^210 * h)^2 := by
    have he : 71^207 ∣ 2450 * den * 2^210 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
    have h208 : 71^208 ∣ 2450 * den * 2^210 * h := by
      rw [pow_succ]
      exact Nat.mul_dvd_mul he hd
    exact dvd_trans (pow_dvd_pow _ (by decide : 415 ≤ 208*2))
      (by rw [pow_mul]; exact pow_dvd_pow_of_dvd h208 _)
  have zr := (ZMod.natCast_eq_zero_iff _ M).mpr dv
  have z := congrArg (algebraMap R A) zr
  rw [map_natCast,map_zero] at z
  simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at z
  exact z

theorem prime_to {h I : ℕ} (hi : ¬ 71 ∣ I)
    (nz : (994:A)^2 * aeval (ev root) num ^ 2 ≠ 0)
    (eq : 2450 * (den:ℝ) * 2^210 * h = 994 * ‖aeval characterRoot num‖ * I) : ¬ 71 ∣ h := by
  have ec := congrArg (fun r : ℝ => (r:ℂ)^2) eq
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,
    Complex.ofReal_natCast] at ec
  rw [mul_pow (994 * _),mul_pow 994,Variable497Reality.square] at ec
  let f : ℤ[X] := (2450 * den * 2^210 * h)^2
  let g : ℤ[X] := 994^2 * num^2 * I^2
  have rel : aeval characterRoot f = aeval characterRoot g := by
    simpa only [f,g,map_pow,map_mul,map_natCast,map_ofNat] using ec
  have sp := Variable497Transport.transfer (by decide) root_order place rel
  simp only [f,g,map_pow,map_mul,map_natCast,map_ofNat] at sp
  intro hd
  rw [killed hd,eq_comm] at sp
  have ui : IsUnit (I:R) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 71) (by decide : 0 < 415)).mpr hi
  have ua : IsUnit (I:A) := by simpa only [map_natCast] using ui.map (algebraMap R A)
  exact nz ((ua.pow 2).mul_left_eq_zero.mp sp)

#print axioms prime_to
end Proofs.Beal.Variable497Valuation
