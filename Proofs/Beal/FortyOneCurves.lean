module

public import Proofs.Beal.FortyOneBases
public import Proofs.Beal.FortyOneExclusion
public import Proofs.Beal.FortyOneTangents
import Mathlib.Tactic

/-! # The three genus-three curves over the global and local fixed fields

The branches from the integer descent give nonsplit covers over both
fixed fields. We identify their parameters with the squares of the
anti-invariant elements at z⁷ and specialize the exclusion criterion.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneCurves

open Polynomial FortyOneFields FortyOneBases FortyOneCover FortyOneLocalization
open FortyOneIntegral (Ambient)
open FortyOneCharacter (Branch ratio)
open FortyOneRealFactor (realTrace)
open FortyOneBranches (ratioSquared)
noncomputable section
set_option maxRecDepth 5000

def scale {k : Type*} [Field k] (b : Branch) (t : k) : k :=
  match b with
  | .axis => (2-t)^4/2
  | .unramified => 41^3/2
  | .ramified => 64*41^6

theorem map_scale {k l : Type*} [Field k] [Field l] (f : k →+* l) (b : Branch) (t : k) :
    f (scale b t) = scale b (f t) := by
  cases b <;> simp only [scale, map_div₀, map_sub, map_mul, map_pow, map_ofNat]

theorem map_beta {k l : Type*} [Field k] [Field l] (f : k →+* l) (b : Branch) (w : k) :
    f (FortyOneTangents.beta b w) = FortyOneTangents.beta b (f w) := by
  cases b <;> simp only [FortyOneTangents.beta, FortyOneTangents.delta, ratio, map_div₀,
    map_sub, map_add, map_mul, map_pow, map_inv₀, map_one, map_ofNat]

def globalBeta (b : Branch) : E := FortyOneTangents.beta b (z^7)
def localBeta (b : Branch) : Ambient := embedding (globalBeta b)

theorem localBeta_formula (b : Branch) :
    localBeta b = FortyOneTangents.beta b (FortyOneIntegral.z^7) := by
  rw [localBeta, globalBeta, map_beta, map_pow, embedding_z]

theorem globalBeta_formula (b : Branch) :
    globalBeta b = scale b (z^7 + (z^7)⁻¹) * ratio (z^7) := by
  cases b <;> simp only [globalBeta, FortyOneTangents.beta, FortyOneTangents.delta, scale,
    show (2:E)^6 = 64 by norm_num]

theorem z_seven_primitive : IsPrimitiveRoot (z^7) 41 := z_primitive.pow_of_coprime 7 (by decide)

theorem globalBeta_ne_zero (b : Branch) : globalBeta b ≠ 0 := by
  have hn := z_seven_primitive.ne_zero (by decide : 41 ≠ 0)
  have ho := z_seven_primitive.ne_one (by decide)
  have hd := FortyOneBranches.delta_ne_zero hn ho
  have hp : 1 + z^7 ≠ 0 := by
    intro e
    apply (z_seven_primitive.pow_of_coprime 2 (by decide)).ne_one (by decide)
    rw [eq_neg_of_add_eq_zero_right e, neg_sq, one_pow]
  rw [globalBeta_formula]
  refine mul_ne_zero ?_ (div_ne_zero hp (sub_ne_zero.mpr ho.symm))
  cases b <;> simp [scale, hd]

theorem globalBeta_neg (b : Branch) : j (globalBeta b) = -globalBeta b := by
  have hn := z_seven_primitive.ne_zero (by decide : 41 ≠ 0)
  have hz : j (z^7) = (z^7)⁻¹ := by rw [map_pow, j_z, inv_pow]
  have hr : j (ratio (z^7)) = -ratio (z^7) := by
    simp only [ratio, map_div₀, map_one, map_sub, map_add, hz]
    rw [show 1 + (z^7)⁻¹ = (1+z^7)/z^7 by
          rw [eq_div_iff hn, add_mul, one_mul, inv_mul_cancel₀ hn, add_comm],
      show 1 - (z^7)⁻¹ = -(1-z^7)/z^7 by
          rw [eq_div_iff hn, sub_mul, one_mul, inv_mul_cancel₀ hn, neg_sub],
      div_div_div_cancel_right₀ hn, div_neg]
  have hs : j (scale b (z^7 + (z^7)⁻¹)) = scale b (z^7 + (z^7)⁻¹) := by
    rw [← show globalBase.subtype (realMap realTrace) = _ from realMap_trace, ← map_scale]
    exact global_fixed _
  rw [globalBeta_formula, map_mul, hs, hr, mul_neg]

theorem localBeta_ne_zero (b : Branch) : localBeta b ≠ 0 :=
  (map_ne_zero embedding).mpr (globalBeta_ne_zero b)

theorem localBeta_neg (b : Branch) : J (localBeta b) = -localBeta b := by
  rw [localBeta, ← j_embeds, globalBeta_neg, map_neg]

theorem localBeta_fixed (b : Branch) : H (localBeta b) = localBeta b := by
  rw [localBeta_formula, map_beta, map_pow, H_z]

def globalD (b : Branch) : globalBase :=
  ⟨globalBeta b ^ 2, mem_globalBase.mpr (by rw [map_pow, globalBeta_neg, neg_sq])⟩

def localD (b : Branch) : localBase := baseMap (globalD b)

theorem globalBeta_square (b : Branch) :
    globalBeta b ^ 2 = algebraMap globalBase E (globalD b) := rfl

theorem localBeta_square (b : Branch) :
    localBeta b ^ 2 = algebraMap localBase Ambient (localD b) := by
  rw [localBeta, ← map_pow]
  rfl

/-- The constant term in the coordinates of the integer descent. -/
theorem globalD_formula (b : Branch) :
    globalD b = scale b (realMap realTrace)^2 * ratioSquared (realMap realTrace) := by
  apply globalBase.subtype.injective
  rw [map_mul, map_pow, map_scale]
  have eq : globalBase.subtype (ratioSquared (realMap realTrace)) =
      ratioSquared (globalBase.subtype (realMap realTrace)) := by
    rw [ratioSquared, ratioSquared, map_div₀, map_sub, map_sub, map_ofNat, map_ofNat]
  rw [eq, show globalBase.subtype (realMap realTrace) = _ from realMap_trace,
    FortyOneBranches.ratio_square (z_seven_primitive.ne_zero (by decide))
      (z_seven_primitive.ne_one (by decide))]
  change globalBeta b ^ 2 = _
  rw [globalBeta_formula, mul_pow]
  rfl

theorem globalD_realMap (b : Branch) :
    globalD b = realMap (scale b realTrace ^ 2 * ratioSquared realTrace) := by
  rw [globalD_formula, map_mul, map_pow, map_scale]
  simp only [ratioSquared, map_div₀, map_sub, map_ofNat]

theorem local_nonsquare (b : Branch) (x : localBase) : x^2 ≠ localD b := by
  intro eq
  have sq : (x:Ambient)^2 = localBeta b ^ 2 := by
    rw [localBeta_square, ← eq, map_pow]
    rfl
  have fixed := local_fixed x
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with pos | neg
  · rw [pos, localBeta_neg] at fixed
    exact localBeta_ne_zero b (CharZero.neg_eq_self_iff.mp fixed)
  · rw [neg, map_neg, localBeta_neg, neg_neg] at fixed
    exact localBeta_ne_zero b (CharZero.eq_neg_self_iff.mp fixed)

theorem global_nonsquare (b : Branch) (x : globalBase) : x^2 ≠ globalD b := by
  intro eq
  exact local_nonsquare b (baseMap x) (by rw [← map_pow, eq, localD])

theorem globalD_ne_zero (b : Branch) : globalD b ≠ 0 := by
  intro eq
  exact global_nonsquare b 0 (by rw [eq, zero_pow (by decide : 2 ≠ 0)])

theorem localD_ne_zero (b : Branch) : localD b ≠ 0 :=
  (map_ne_zero baseMap).mpr (globalD_ne_zero b)

instance globalIrred (b : Branch) : Fact (Irreducible (branchPoly (globalD b))) :=
  ⟨irreducible_X_pow_sub_C_of_prime (by decide) (global_nonsquare b)⟩
instance localIrred (b : Branch) : Fact (Irreducible (branchPoly (localD b))) :=
  ⟨irreducible_X_pow_sub_C_of_prime (by decide) (local_nonsquare b)⟩
instance globalDed (b : Branch) : IsDedekindDomain (Cover (globalD b)) :=
  cover_dedekind (globalD_ne_zero b)
instance localDed (b : Branch) : IsDedekindDomain (Cover (localD b)) :=
  cover_dedekind (localD_ne_zero b)

abbrev Global (b : Branch) := ClassGroup (Cover (globalD b))
abbrev Local (b : Branch) := ClassGroup (Cover (localD b))

def loc (b : Branch) : Global b →* Local b :=
  classMap baseMap (show baseMap (globalD b) = localD b from rfl)

def character (b : Branch) : Local b →* SeventhClasses Ambient :=
  signedCharacter (localBeta b) (localBeta_square b)

theorem exclude (b : Branch) (m : ℕ) (P : Local b)
    (hp : P^(7^m : ℕ) ∈ Set.range (loc b))
    (fixed : seventhMap H (character b P) = character b P) : character b P = 1 := by
  have hs : FortyOneExclusion.Scale (z^7) (scale b (z^7 + (z^7)⁻¹)) := by
    cases b <;> simp [FortyOneExclusion.Scale, scale]
  exact FortyOneExclusion.exclusion (e := localD b) z_seven_primitive hs (globalBeta_formula b)
    (globalBeta_square b) global_fixed (globalBeta_neg b) baseMap rfl rfl
    (localBeta_square b) rfl FortyOneBases.degree FortyOneBases.root root_primitive m P hp fixed

#print axioms globalD_formula
#print axioms local_nonsquare
#print axioms exclude

end
end Proofs.Beal.FortyOneCurves
