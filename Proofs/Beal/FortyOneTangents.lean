module

public import Proofs.Beal.FortyOneTargets
import all Proofs.Beal.FortyOneCharacter

/-! # Scaled tangent vectors for the three curves in characteristic seven

In the residue field the 41st root defining the curve is z = w⁷. The
seventh root of the branch parameter scales the three differential
coordinates by its first, third and fifth powers respectively.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneTangents

open FortyOneCharacter FortyOneDigit FortyOneTargets

variable {K : Type*} [Field K]

def delta (z : K) : K := 2 - (z + z⁻¹)

/-- The square of this element is the constant in the curve equation. -/
def beta (br : Branch) (z : K) : K :=
  match br with
  | .axis => delta z ^ 4 / 2 * ratio z
  | .unramified => 41 ^ 3 / 2 * ratio z
  | .ramified => 2 ^ 6 * 41 ^ 6 * ratio z

/-- The unscaled tangent for m = 1, 3, 5. On the axis these are the
three values at X = δ of (X + γ²)ⁱ/δ², in descending order of i. -/
def tangent (m : ℕ) (br : Branch) (δ γ : K) : K :=
  match br with
  | .axis => (δ + γ ^ 2) ^ ((5 - m) / 2) / δ ^ 2
  | _ => if m = 1 then 1 else 0

variable [CharP K 7] {w γ : K}

private theorem den_ne_zero {z : K} (hz : z ≠ 0) (h₁ : 1 - z ≠ 0) (br : Branch) :
    den br z ≠ 0 := by
  have h₂ : (2 : K) ≠ 0 := by grind
  cases br
  · exact mul_ne_zero h₂ (pow_ne_zero 4 hz)
  · exact mul_ne_zero h₂ h₁
  · exact h₁

/-- The numerator and denominator used in the lift encode the three
normalizations of the actual branch parameter. -/
theorem beta_spec {z : K} (hz : z ≠ 0) (h₁ : 1 - z ≠ 0) (br : Branch) :
    beta br z * den br z = num br z := by
  have h₂ : (2 : K) ≠ 0 := by grind
  cases br <;> simp only [beta, den, num, delta, ratio] <;> field_simp
  ring

theorem gamma_eq (hw : IsPrimitiveRoot w 41) (br : Branch)
    (hγ : γ * den br w = num br w) : γ = beta br w := by
  have hn := hw.ne_zero (by decide : 41 ≠ 0)
  have h₁ := sub_ne_zero.mpr (hw.ne_one (by decide)).symm
  exact mul_right_cancel₀ (den_ne_zero hn h₁ br) (hγ.trans (beta_spec hn h₁ br).symm)

theorem gamma_power (hw : IsPrimitiveRoot w 41) (br : Branch)
    (hγ : γ * den br w = num br w) : γ ^ 7 = beta br (w ^ 7) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [gamma_eq hw br hγ]
  change frobenius K 7 (beta br w) = beta br (frobenius K 7 w)
  cases br <;> simp only [beta, delta, ratio, map_mul, map_div₀, map_add, map_sub,
    map_pow, map_inv₀, map_ofNat, map_one]

private theorem delta_ratio (hw : IsPrimitiveRoot w 41) :
    delta w = 4 / (1 - ratio w ^ 2) := by
  have hn := hw.ne_zero (by decide : 41 ≠ 0)
  have h₁ := sub_ne_zero.mpr (hw.ne_one (by decide)).symm
  rw [eq_div_iff (ratio_units hw).2]
  unfold delta ratio
  field_simp
  ring

theorem delta_power (hw : IsPrimitiveRoot w 41) :
    delta (w ^ 7) = 4 / (1 - ratio w ^ 2) ^ 7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h : delta (w ^ 7) = delta w ^ 7 := by
    change delta (frobenius K 7 w) = frobenius K 7 (delta w)
    rw [delta, delta, map_sub, map_add, map_inv₀, map_ofNat]
  rw [h, delta_ratio hw, div_pow, show (4 : K) ^ 7 = 4 by grind]

private theorem axis_coordinates (hw : IsPrimitiveRoot w 41)
    (hγ : γ * den .axis w = num .axis w) :
    γ = 2 * ratio w / (1 - ratio w ^ 2) ^ 4 ∧
      delta (w ^ 7) + γ ^ 2 = 4 / (1 - ratio w ^ 2) ^ 8 := by
  have h₂ : (2 : K) ≠ 0 := by grind
  have hH := (ratio_units hw).2
  have hg : γ = 2 * ratio w / (1 - ratio w ^ 2) ^ 4 := by
    rw [gamma_eq hw .axis hγ, beta, delta_ratio hw, div_pow, show (4 : K) ^ 4 = 4 by grind]
    field_simp
    ring
  refine ⟨hg, ?_⟩
  rw [hg, delta_power hw]
  field_simp
  ring

/-- The three scaled coordinates agree with the targets used by both
the finite span and the signed character obstruction. -/
theorem scaled_targets (hw : IsPrimitiveRoot w 41) (br : Branch)
    (hγ : γ * den br w = num br w) :
    γ * tangent 1 br (delta (w ^ 7)) γ = firstTarget br (ratio w) ∧
    γ ^ 3 * tangent 3 br (delta (w ^ 7)) γ = higherTarget 2 br (ratio w) ∧
    γ ^ 5 * tangent 5 br (delta (w ^ 7)) γ = higherTarget 4 br (ratio w) := by
  have h₂ : (2 : K) ≠ 0 := by grind
  cases br with
  | axis =>
    obtain ⟨hg, hsum⟩ := axis_coordinates hw hγ
    have hH := (ratio_units hw).2
    have h₄ : (4 : K) ≠ 0 := by grind
    simp only [tangent, hsum, higherTarget, firstTarget]
    rw [hg, delta_power hw]
    norm_num
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
  | unramified =>
    rw [gamma_eq hw .unramified hγ]
    have hc : (41 : K) ^ 3 / 2 = 3 := (div_eq_iff h₂).mpr (by grind)
    simp [tangent, beta, hc, firstTarget, higherTarget]
  | ramified =>
    rw [gamma_eq hw .ramified hγ]
    have hc : (2 : K) ^ 6 * 41 ^ 6 = 1 := by grind
    simp [tangent, beta, hc, firstTarget, higherTarget]

#print axioms beta_spec
#print axioms gamma_eq
#print axioms gamma_power
#print axioms delta_power
#print axioms scaled_targets

end Proofs.Beal.FortyOneTangents
