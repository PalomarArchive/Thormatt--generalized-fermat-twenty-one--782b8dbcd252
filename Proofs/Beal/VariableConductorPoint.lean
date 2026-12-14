module

public import Proofs.Beal.VariableCommonDepth
import all Proofs.Beal.VariableCommonDepth
import all Proofs.Beal.VariableNumerators
import all Proofs.Beal.VariableAwayNumerators
import all Proofs.Beal.VariableSubstitution
import Mathlib.Tactic

/-! # Infinity points for the conductor twists

Given p^(2k) Q = δ y^q and a+b = p^(q−1) u^q the affine coordinates
are 4y/u² and 2^(q−1) p^k (a−b)/u^q. The twist multiplies the branch
ordinate by p^k. It preserves the depth at every place over q.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorPoint
open NumberField VariableCusp VariableRealFactor VariableSubstitution
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

section Scale
variable {L M : Type*} [Field L] [Field M]

def scale (p q k : ℕ) {F : Type*} [Field F] : F :=
  2^(q-1)*(p:F)^(q-1+k)

theorem map_scale (f : L →+* M) (p q k : ℕ) :
    f (scale p q k) = scale p q k := by
  rw [scale,scale,map_mul,map_pow,map_pow,map_natCast,map_ofNat]

theorem scale_eq (p q k : ℕ) :
    (scale p q k : L) = (p:L)^k * (2^(q-1)*(p:L)^(q-1)) := by
  rw [scale,pow_add]
  ring

/-- The chosen square root agrees with the sign at the chosen embedding. -/
def beta (p q k : ℕ) (z : L) : L := scale p q k * ((1+z)/(1-z))

theorem map_beta (f : L →+* M) (p q k : ℕ) (z : L) :
    f (beta p q k z) = beta p q k (f z) := by
  rw [beta,beta,map_mul,map_scale,map_div₀,map_add,map_sub,map_one]

theorem beta_inverse (p q k : ℕ) {z : L} (hz : z ≠ 0) (hn : z ≠ 1) :
    beta p q k z⁻¹ = -beta p q k z := by
  have hi : 1-z⁻¹ ≠ 0 := sub_ne_zero.mpr (by simpa using hn)
  have e : (1+z⁻¹)/(1-z⁻¹) = -((1+z)/(1-z)) := by
    field_simp [hi,sub_ne_zero.mpr hn.symm]
    ring
  rw [beta,beta,e,mul_neg]

end Scale

variable {K : Type*} [Field K] [NumberField K] {p q k g : ℕ} [hp : Fact p.Prime]
variable {z : K} {hz : IsPrimitiveRoot z p} {a b u : ℤ}
variable {P P₀ : Option (F K × F K)}

theorem beta_square [IsCMField K] (hz : IsPrimitiveRoot z p) (q k : ℕ) :
    beta p q k z ^ 2 = algebraMap (F K) K (constant (D hz) (scale p q k)) := by
  rw [map_constant,map_scale,beta]

/-- The point and its reference are chosen before localization. -/
inductive Global (hz : IsPrimitiveRoot z p) (q : ℕ) (a b : ℤ) (k : ℕ) :
    Option (F K × F K) → Option (F K × F K) → Prop where
  | ramified (u : ℤ) (y : O K) (hu : u ≠ 0) (hqu : (q:ℤ) ∣ u)
      (hc : ¬(q:ℤ) ∣ (p:ℤ)^(q-1)) (hn : ¬(q:ℤ) ∣ 2^(q-1)*(p:ℤ)^k*(a-b))
      (hsum : a+b = (p:ℤ)^(q-1)*u^q)
      (curve : (2^(q-1)*(p:F K)^k*((a:F K)-b)/(u:F K)^q)^2 =
        (4*(y:F K)/(u:F K)^2)^q + constant (D hz) (scale p q k)) :
      Global hz q a b k
        (some (4*(y:F K)/(u:F K)^2, 2^(q-1)*(p:F K)^k*((a:F K)-b)/(u:F K)^q)) none

theorem Global.onCurve (h : Global hz q a b k P P₀) :
    OnCurve q (constant (D hz) (scale p q k)) P ∧
    OnCurve q (constant (D hz) (scale p q k)) P₀ := by
  cases h with
  | ramified _ _ _ _ _ _ _ curve =>
    simp only [OnCurve,curve,add_sub_cancel_right,and_self]

variable [hq : Fact q.Prime]

/-- The conductor exponent is unrestricted. In particular every exponent
provided by the real unit correction is allowed. -/
theorem choose_points [IsCMField K] (hz : IsPrimitiveRoot z p) (ho : Odd q)
    (hpq : q ≠ p) {y : O K} (hu : u ≠ 0) (hqu : (q:ℤ) ∣ u) (hqab : ¬(q:ℤ) ∣ a*b)
    (hsum : a+b = (p:ℤ)^(q-1)*u^q)
    (hQ : (p:O K)^(2*k)*quadratic hz a b = delta hz*y^q) :
    ∃ P P₀, Global hz q a b k P P₀ := by
  have hg : 2*(q/2)+1=q := by obtain ⟨g,hg⟩ := ho; omega
  have hdv : (q:ℤ)^2 ∣ a+b := by
    rw [hsum]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd hqu 2).trans (pow_dvd_pow u hq.out.two_le)) _
  have prime := Nat.prime_iff_prime_int.mp hq.out
  have unit (m : ℕ) : ¬(q:ℤ) ∣ (p:ℤ)^m := fun h =>
    away_conductor_ne hpq (prime.dvd_of_dvd_pow h)
  have hn : ¬(q:ℤ) ∣ 2^(q-1)*(p:ℤ)^k*(a-b) := by
    intro he
    have h := (prime.dvd_or_dvd he).resolve_right (difference_unit hg hdv hqab)
    exact two_nondvd hg (prime.dvd_of_dvd_pow ((prime.dvd_or_dvd h).resolve_right (unit k)))
  refine ⟨_,_,.ramified u y hu hqu (unit _) hn hsum ?_⟩
  have hs' : (a:F K)+b = (p:F K)^(q-1)*(u:F K)^q := by exact_mod_cast hsum
  have hQ' : (p:F K)^(2*k)*(((a:F K)+b)^2-D hz*((a:F K)*b)) = D hz*(y:F K)^q := by
    simpa only [quadratic,D,map_sub,map_add,map_mul,map_pow,map_intCast,map_natCast] using
      congrArg (algebraMap (O K) (F K)) hQ
  have hu' : (u:F K) ≠ 0 := by exact_mod_cast hu
  have sc : (scale p q k : F K) = 2^(q-1)*(p:F K)^k*(p:F K)^(q-1) := by
    rw [scale_eq]
    ring
  rw [sc]
  apply substitution (D_ne_zero hz) hu' hs'
  have h2q : ((2:F K)^(q-1))^2 = 4^(q-1) := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  rw [mul_pow,h2q,←pow_mul (p:F K) k 2,Nat.mul_comm k 2,←mul_assoc,←pow_succ',
    Nat.sub_add_cancel ho.pos,mul_assoc,hQ',mul_pow]
  ring

variable {R E M : Type*} [CommRing R] [Field E] [Field M]
variable {π : R →+* E} {ι : R →+* M} {x d : R} {S : R → R} [CharP E q]
variable [CharZero M] [IsAdicComplete (Ideal.span {(q:R)}) R] [IsDomain R] [CharZero R]

/-- Every compatible place has the same depth, independent of the twist. -/
theorem Global.common_parameters (h : Global hz q a b k P P₀)
    (hg : 2*g+1=q) (surj : Function.Surjective π) (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r)
    (ρ : O K →+* R) (hι : Function.Injective ι) (φ : F K →+* M)
    (compat : ∀ y : O K, φ (y:F K) = ι (ρ y)) (hd : (q:R) ∣ x^q+d)
    (hc : φ (constant (D hz) (scale p q k)) = ι d)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1) :
    ∃ (t t₀ r : R) (l : E),
      Pair q g π ι φ x S infinityTarget P P₀ t t₀ r (Branch.ramified.depth q a b) l := by
  cases h with
  | ramified u y hu hqu hc' hn hsum curve =>
    have dep := depth_of_sum hu hc' hsum
    simp only [Branch.depth,dep]
    have h1 : ¬(q:ℤ) ∣ 1 := (Nat.prime_iff_prime_int.mp hq.out).not_dvd_one
    apply fixed_infinity hg surj ker hι φ hd hc hs hr (X:=4*ρ y) hu hqu hn h1 curve
    · rw [map_div₀,map_mul,map_ofNat,compat,map_pow,map_intCast,map_mul,map_ofNat]
    · simp only [map_div₀,map_mul,map_pow,map_sub,map_ofNat,map_natCast,map_intCast,
        Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_sub,Int.cast_ofNat,Int.cast_one,
        inv_one,mul_one]

#print axioms map_scale
#print axioms scale_eq
#print axioms map_beta
#print axioms beta_inverse
#print axioms beta_square
#print axioms choose_points
#print axioms Global.onCurve
#print axioms Global.common_parameters

end
end Proofs.Beal.VariableConductorPoint
