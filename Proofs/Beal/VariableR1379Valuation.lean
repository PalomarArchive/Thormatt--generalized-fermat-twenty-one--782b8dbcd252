module

public import Proofs.Beal.VariableR1379Reality
public import Proofs.Beal.VariableR1379Bernoulli
public import Proofs.Beal.VariableR1379Specialize
import Mathlib.Tactic

/-! # Reduction of the class formula modulo 197

The polynomial multiplier clears all Bernoulli denominators except
one factor of 197. The roots of unity supply exactly that factor.
No inverse of the multiplier is required in the residue algebra.
-/

@[expose] public section
namespace Proofs.Beal.VariableR1379Valuation
open Polynomial Finset VariableR1379Bernoulli VariableR1379Pair VariableR1379Specialize
open VariableR1379Parity (characterRoot root_order oddChars primitiveBernoulli)
open VariableR1379Reality (inverse_odd square)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

theorem cleared {h I K : ℕ}
    (eq : (K:ℝ) * 2^588 * h =
      2758 * 588 * (∏ χ ∈ oddChars, ‖primitiveBernoulli χ‖) * I) :
    ((K:ℂ) * 2^588 * h * aeval characterRoot mult)^2 =
      (14 * 588 * (I:ℂ))^2 * aeval characterRoot num ^ 2 := by
  have hs : ((∏ χ ∈ oddChars, ‖primitiveBernoulli χ‖ : ℝ) : ℂ)^2 =
      (∏ χ ∈ oddChars, primitiveBernoulli χ)^2 := by
    apply square oddChars
    intro χ hχ
    exact mem_filter.mpr ⟨mem_univ _,inverse_odd χ (mem_filter.mp hχ).2⟩
  have ec := congrArg (fun r : ℝ => (r:ℂ)) eq
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,
    Complex.ofReal_natCast] at ec
  rw [ec,actual_product]
  simp only [mul_pow,hs]
  ring

theorem prime_to {h I K : ℕ} (hi : ¬ 197 ∣ I)
    (nz : aeval (ev root) num ^ 2 ≠ 0)
    (eq : (K:ℝ) * 2^588 * h =
      2758 * 588 * (∏ χ ∈ oddChars, ‖primitiveBernoulli χ‖) * I) : ¬ 197 ∣ h := by
  let f : ℤ[X] := (K * 2^588 * h * mult)^2
  let g : ℤ[X] := (14 * 588 * I)^2 * num^2
  have rel : aeval characterRoot f = aeval characterRoot g := by
    simpa only [f,g,map_pow,map_mul,map_natCast,map_ofNat] using cleared eq
  have sp := Variable497Transport.transfer (by decide) root_order place rel
  simp only [f,g,map_pow,map_mul,map_natCast,map_ofNat] at sp
  intro hd
  have zr : (h:R) = 0 := (ZMod.natCast_eq_zero_iff _ M).mpr (by simpa [M] using hd)
  have za : (h:A) = 0 := by simpa only [map_natCast,map_zero] using congrArg (algebraMap R A) zr
  rw [za,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),eq_comm] at sp
  have dvd : ¬ 197 ∣ 14 * 588 * I := by
    rw [Nat.Prime.dvd_mul (by decide : Nat.Prime 197)]
    exact not_or.mpr ⟨by decide,hi⟩
  have ui : IsUnit ((14*588*I:ℕ):R) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 197) (by decide : 0 < 1)).mpr dvd
  have ua : IsUnit (14 * 588 * (I:A)) := by
    simpa only [map_mul,map_ofNat,map_natCast,Nat.cast_mul,Nat.cast_ofNat] using ui.map (algebraMap R A)
  exact nz ((ua.pow 2).mul_right_eq_zero.mp sp)

#print axioms cleared
#print axioms prime_to
end
end Proofs.Beal.VariableR1379Valuation
