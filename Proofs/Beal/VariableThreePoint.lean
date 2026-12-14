module

public import Proofs.Beal.VariableCommonDepth
import all Proofs.Beal.VariableCommonDepth
import all Proofs.Beal.VariableNumerators
import all Proofs.Beal.VariableAwayNumerators
import all Proofs.Beal.VariableSubstitution
import Mathlib.Tactic

/-! # Both global point pairs with coefficient three

The abscissa numerator and the ordinate numerator are the usual ones
for the negative diagonal. The sum contributes an additional factor of
three to the multiplier in the curve constant. This factor is a q-unit.
Both pairs have reference point infinity and the same depth formula.
-/

@[expose] public section
namespace Proofs.Beal.VariableThreePoint
open NumberField VariableCusp VariableRealFactor VariableSubstitution
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

/-- The Boolean records whether the conductor divides the sum. -/
def scale (p q : ℕ) (e : Bool) {F : Type*} [Field F] : F :=
  if e then 3*2^(q-1)*(p:F)^(q-1) else 3*(p:F)^(VariableRealUnit.scale p q)/2

variable {K : Type*} [Field K] [NumberField K] {p q g : ℕ} [hp : Fact p.Prime]
variable {z : K} {hz : IsPrimitiveRoot z p} {a b u : ℤ} {e : Bool}
variable {P P₀ : Option (F K × F K)}

/-- Both branches use a rational ordinate numerator n/w and integral X. -/
inductive Global (hz : IsPrimitiveRoot z p) (q : ℕ) (a b : ℤ) (e : Bool) :
    Option (F K × F K) → Option (F K × F K) → Prop where
  | infinity (u c n w : ℤ) (X : O K) (hu : u ≠ 0) (hqu : (q:ℤ) ∣ u)
      (hc : ¬ (q:ℤ) ∣ c) (hn : ¬ (q:ℤ) ∣ n) (hw : ¬ (q:ℤ) ∣ w) (hsum : a+b = c*u^q)
      (curve : ((n:F K)*(w:F K)⁻¹/(u:F K)^q)^2 =
        ((X:F K)/(u:F K)^2)^q + constant (D hz) (scale p q e)) :
      Global hz q a b e (some ((X:F K)/(u:F K)^2, (n:F K)*(w:F K)⁻¹/(u:F K)^q)) none

theorem Global.onCurve (h : Global hz q a b e P P₀) :
    OnCurve q (constant (D hz) (scale p q e)) P ∧
    OnCurve q (constant (D hz) (scale p q e)) P₀ := by
  cases h with
  | infinity _ _ _ _ _ _ _ _ _ _ _ curve =>
    simp only [OnCurve,curve,add_sub_cancel_right,and_self]

variable [hq : Fact q.Prime]

private theorem three_nondvd (h3 : q ≠ 3) : ¬ (q:ℤ) ∣ 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact away_conductor_ne h3

private theorem units {c : ℤ} (ho : Odd q) (hqu : (q:ℤ) ∣ u) (hqab : ¬ (q:ℤ) ∣ a*b)
    (hsum : a+b = c*u^q) : ¬ (q:ℤ) ∣ 2 ∧ ¬ (q:ℤ) ∣ a-b := by
  have hg : 2*(q/2)+1=q := by obtain ⟨g,hg⟩ := ho; omega
  have hdv : (q:ℤ)^2 ∣ a+b := by
    rw [hsum]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd hqu 2).trans (pow_dvd_pow u hq.out.two_le)) _
  exact ⟨two_nondvd hg,difference_unit hg hdv hqab⟩

theorem choose_ramified [IsCMField K] (hz : IsPrimitiveRoot z p) (ho : Odd q)
    (hpq : q ≠ p) (h3 : q ≠ 3) {y : O K}
    (hu : u ≠ 0) (hqu : (q:ℤ) ∣ u) (hqab : ¬(q:ℤ) ∣ a*b)
    (hsum : a+b = 3*(p:ℤ)^(q-1)*u^q) (hQ : quadratic hz a b = delta hz * y^q) :
    ∃ P P₀, Global hz q a b true P P₀ := by
  obtain ⟨h2,hd⟩ := units ho hqu hqab hsum
  have prime := Nat.prime_iff_prime_int.mp hq.out
  have hc : ¬(q:ℤ) ∣ 3*(p:ℤ)^(q-1) := fun h =>
    away_conductor_ne hpq (prime.dvd_of_dvd_pow ((prime.dvd_or_dvd h).resolve_left (three_nondvd h3)))
  have hn : ¬(q:ℤ) ∣ 2^(q-1)*(a-b) := fun h =>
    h2 (prime.dvd_of_dvd_pow ((prime.dvd_or_dvd h).resolve_right hd))
  refine ⟨_,_,.infinity u _ _ _ (4*y) hu hqu hc hn prime.not_dvd_one hsum ?_⟩
  have hs' : (a:F K)+b = 3*(p:F K)^(q-1)*(u:F K)^q := by exact_mod_cast hsum
  have hQ' : ((a:F K)+b)^2 - D hz*((a:F K)*b) = D hz*(y:F K)^q := by
    simpa only [quadratic,D,map_sub,map_add,map_mul,map_pow,map_intCast] using
      congrArg (algebraMap (O K) (F K)) hQ
  have hu' : (u:F K) ≠ 0 := by exact_mod_cast hu
  have sc : (scale p q true : F K) = 2^(q-1)*(3*(p:F K)^(q-1)) := by
    simp only [scale,ite_true]
    ring
  simp only [sc,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_sub,Int.cast_one,inv_one,mul_one,
    map_mul,map_ofNat]
  apply substitution (D_ne_zero hz) hu' hs'
  have h2q : ((2:F K)^(q-1))^2 = 4^(q-1) := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  rw [hQ',h2q,←pow_succ',Nat.sub_add_cancel ho.pos,mul_pow]
  ring

theorem choose_unramified [IsCMField K] (hz : IsPrimitiveRoot z p) (ho : Odd q)
    (hpq : q ≠ p) (h3 : q ≠ 3) {y : O K}
    (hu : u ≠ 0) (hqu : (q:ℤ) ∣ u) (hqab : ¬(q:ℤ) ∣ a*b)
    (hsum : a+b = 3*u^q)
    (hQ : (p:O K)^(2*VariableRealUnit.scale p q)*quadratic hz a b = delta hz*y^q) :
    ∃ P P₀, Global hz q a b false P P₀ := by
  obtain ⟨h2,hd⟩ := units ho hqu hqab hsum
  have prime := Nat.prime_iff_prime_int.mp hq.out
  let k := VariableRealUnit.scale p q
  have hn : ¬(q:ℤ) ∣ (p:ℤ)^k*(a-b) := fun h =>
    away_conductor_ne hpq (prime.dvd_of_dvd_pow ((prime.dvd_or_dvd h).resolve_right hd))
  refine ⟨_,_,.infinity u _ _ _ y hu hqu (three_nondvd h3) hn h2 hsum ?_⟩
  have hs' : (a:F K)+b = 3*(u:F K)^q := by exact_mod_cast hsum
  have hQ' : (p:F K)^(2*k)*(((a:F K)+b)^2-D hz*((a:F K)*b)) = D hz*(y:F K)^q := by
    simpa only [quadratic,D,map_sub,map_add,map_mul,map_pow,map_intCast,map_natCast] using
      congrArg (algebraMap (O K) (F K)) hQ
  have hu' : (u:F K) ≠ 0 := by exact_mod_cast hu
  have sc : (scale p q false : F K) = (p:F K)^k/2*3 := by
    simp only [scale,k,Bool.false_eq_true,ite_false]
    ring
  simp only [sc,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_sub,Int.cast_ofNat]
  rw [←div_eq_mul_inv,←div_mul_eq_mul_div]
  apply substitution (D_ne_zero hz) hu' hs'
  rw [div_pow,←pow_mul,Nat.mul_comm k 2,←hQ']
  ring

variable {R E k : Type*} [CommRing R] [Field E] [Field k]
variable {π : R →+* E} {ι : R →+* k} {x d : R} {S : R → R} [CharP E q]
variable [CharZero k] [IsAdicComplete (Ideal.span {(q:R)}) R] [IsDomain R] [CharZero R]

/-- The same fixed depth works before and after localization. -/
theorem Global.common_parameters (h : Global hz q a b e P P₀)
    (hg : 2*g+1=q) (surj : Function.Surjective π) (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r)
    (ρ : O K →+* R) (hι : Function.Injective ι) (φ : F K →+* k)
    (compat : ∀ y : O K, φ (y:F K) = ι (ρ y)) (hd : (q:R) ∣ x^q+d)
    (hc : φ (constant (D hz) (scale p q e)) = ι d)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1) :
    ∃ (t t₀ r : R) (l : E),
      Pair q g π ι φ x S infinityTarget P P₀ t t₀ r (Branch.ramified.depth q a b) l := by
  cases h with
  | infinity u c n w X hu hqu hc' hn hw hsum curve =>
    have dep := depth_of_sum hu hc' hsum
    simp only [Branch.depth,dep]
    apply fixed_infinity hg surj ker hι φ hd hc hs hr (X:=ρ X) hu hqu hn hw curve
    · rw [map_div₀,compat,map_pow,map_intCast]
    · rw [map_div₀,map_mul,map_inv₀,map_pow,map_intCast,map_intCast,map_intCast]

#print axioms choose_ramified
#print axioms choose_unramified
#print axioms Global.onCurve
#print axioms Global.common_parameters

end
end Proofs.Beal.VariableThreePoint
