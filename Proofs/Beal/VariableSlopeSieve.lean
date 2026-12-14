module

public import Proofs.Beal.VariableScalarLift
public import Proofs.Beal.VariableRealUnit
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Tactic

/-! # Replacing the two ramified scalar tests by real-field obstructions

Choose k with (p−1)k+1 divisible by q. Multiplying the real factor by
p^(2k) removes its valuation at the conductor modulo q. On an exceptional
axis this is a q-th power. On the equal slope it is a q-th power times
the circular unit 4−δ. Both identities can be tested at auxiliary primes.
-/

@[expose] public section
namespace Proofs.Beal.VariableSlopeSieve

open NumberField VariableScalarLift VariableRealFactor VariableRealUnit VariableQuotient
noncomputable section
set_option maxHeartbeats 900000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
variable {z : K} (hz : IsPrimitiveRoot z p)

include hz in
theorem equal_unit (hpo : Odd p) : IsUnit (4 - delta hz) := by
  have hz' := hz.pow_of_coprime 2 hpo.coprime_two_left
  obtain ⟨v,hv⟩ :=
    (IsCyclotomicExtension.Rat.associated_sub_one_of_isPrimitiveRoot p hz hz').map
      (Algebra.intNorm (O K) (𝓞 K))
  change delta hz * (v : O K) = delta hz' at hv
  have hv' : (v : O K) = 4 - delta hz := by
    apply mul_left_cancel₀ (delta_ne_zero hz)
    rw [hv]
    apply FaithfulSMul.algebraMap_injective (O K) K
    rw [map_mul,map_sub,map_ofNat,map_delta,map_delta]
    have hz0 := hz.ne_zero hp.out.ne_zero
    field_simp
    ring
  exact hv' ▸ v.isUnit

omit hq in
include hz in
private theorem normalized {a b c : ℤ} {m k : ℕ}
    (hpo : Odd p) (classes : NormClasses q K)
    (hab : IsCoprime a b) (he : a^p+b^p=c^q) (ram : (p:ℤ) ∣ a+b)
    (hk : (p-1)*k+1 = q*m) :
    ∃ (ε : (O K)ˣ) (w : O K),
      (p:O K)^(2*k) * quadratic hz a b = (ε : O K)*w^q := by
  obtain ⟨ε,w,hQ⟩ := unit_representation hz hpo classes hab he (e:=1) (.inr rfl) (by simp [ram])
  obtain ⟨v,hv⟩ := ramification_scale hz
  refine ⟨v^k*ε, (delta hz)^m*w, ?_⟩
  rw [hQ,pow_one,pow_mul,← hv,mul_pow,← pow_mul,
    Units.val_mul, Units.val_pow_eq_pow_val, mul_pow ((delta hz)^m),
    ← pow_mul, Nat.mul_comm m q, ← hk, pow_succ]
  ring

include hz in
private theorem extract {a b c r : ℤ} {m k : ℕ} {d : O K}
    (hpo : Odd p) (cop : q.Coprime p) (classes : NormClasses q K)
    (detect : UnitDetection q K) (hab : IsCoprime a b) (he : a^p+b^p=c^q)
    (ram : (p:ℤ) ∣ a+b) (hk : (p-1)*k+1 = q*m) (hd : IsUnit d)
    (hr : ¬ (q:ℤ) ∣ r) (congr : (q:O K)^2 ∣ quadratic hz a b - d * (r:O K)) :
    ∃ y : O K, (p:O K)^(2*k)*quadratic hz a b = d*y^q := by
  obtain ⟨v,rfl⟩ := hd
  obtain ⟨ε,w,hQ⟩ := normalized hz hpo classes hab he ram hk
  have hprime := Nat.prime_iff_prime_int.mp hq.out
  have hr' : ¬ (q:ℤ) ∣ (p:ℤ)^(2*k)*r := by
    intro h
    exact hprime.not_isUnit (cop.isCoprime.isUnit_of_dvd' dvd_rfl
      (hprime.dvd_of_dvd_pow ((hprime.dvd_or_dvd h).resolve_right hr)))
  have hd : (q:O K)^2 ∣ ((v⁻¹*ε : (O K)ˣ) : O K)*w^q - ((p:ℤ)^(2*k)*r:ℤ) := by
    rw [Units.val_mul, mul_assoc, ← hQ]
    push_cast
    convert dvd_mul_of_dvd_right congr ((v⁻¹ : (O K)ˣ) * (p:O K)^(2*k)) using 1
    rw [mul_sub, mul_left_comm _ (v : O K), ← mul_assoc, ← mul_assoc,
      ← mul_assoc (v : O K), Units.mul_inv, one_mul]
  obtain ⟨u,hu⟩ := detect _ _ _ hr' hd
  refine ⟨(u:O K)*w,?_⟩
  have e : ε = v*u^q := by rw [← hu,mul_inv_cancel_left]
  rw [hQ,e,Units.val_mul,Units.val_pow_eq_pow_val,mul_pow,mul_assoc]

/-- An obstruction to the normalized real factors. It only involves
coprimality, the rational sum and the indicated real q-th power. -/
def RamifiedSieve (q : ℕ) (d : O K) : Prop :=
  ∃ k m : ℕ, (p-1)*k+1 = q*m ∧ ∀ {a b u : ℤ}, IsCoprime a b →
    a+b = (p:ℤ)^(q-1)*u^q →
    (∃ y : O K, (p:O K)^(2*k)*quadratic hz a b = d*y^q) → False

structure Tests (q : ℕ) : Prop where
  coprime : q.Coprime (p-1)
  diagonal : ¬ EqualException p q 0
  axis : AxisException p q → RamifiedSieve hz q 1
  ramified : EqualException p q 1 → RamifiedSieve hz q (4 - delta hz)

include hz in
theorem rule_out_axis (sieve : RamifiedSieve hz q 1)
    (hpo : Odd p) (cop : q.Coprime p) (classes : NormClasses q K)
    (detect : UnitDetection q K) {a b c u : ℤ}
    (hab : IsCoprime a b) (he : a^p+b^p=c^q) (ram : (p:ℤ) ∣ a+b)
    (hs : a+b = (p:ℤ)^(q-1)*u^q) (ha : (q:ℤ)^2 ∣ a*b) : False := by
  obtain ⟨k,m,hk,sieve⟩ := sieve
  have hcop : IsCoprime (a+b) (a*b) := IsCoprime.mul_right
    (by simpa using hab.symm.mul_add_left_left 1) (by simpa using hab.add_mul_left_left 1)
  have hq' : ¬ (q : ℤ) ∣ (a+b)^2 := by
    have prime := Nat.prime_iff_prime_int.mp hq.out
    intro h
    exact prime.not_isUnit (hcop.isUnit_of_dvd' (prime.dvd_of_dvd_pow h)
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans ha))
  apply sieve hab hs
  apply extract hz hpo cop classes detect hab he ram hk isUnit_one hq'
  rw [one_mul, quadratic,Int.cast_pow,Int.cast_add,sub_right_comm,sub_self,zero_sub]
  have ha' := map_dvd (Int.castRingHom (O K)) ha
  simp only [Int.coe_castRingHom,Int.cast_pow,Int.cast_mul,Int.cast_natCast] at ha'
  exact dvd_neg.mpr (dvd_mul_of_dvd_right ha' _)

include hz in
theorem rule_out_equal (sieve : RamifiedSieve hz q (4-delta hz))
    (hpo : Odd p) (cop : q.Coprime p) (classes : NormClasses q K)
    (detect : UnitDetection q K) {a b c u : ℤ}
    (hab : IsCoprime a b) (he : a^p+b^p=c^q) (ram : (p:ℤ) ∣ a+b)
    (hs : a+b = (p:ℤ)^(q-1)*u^q) (ha : (q:ℤ)^2 ∣ a-b) : False := by
  obtain ⟨k,m,hk,sieve⟩ := sieve
  have hr : ¬ (q:ℤ) ∣ a^2 := by
    have prime := Nat.prime_iff_prime_int.mp hq.out
    intro h
    have h₁ := prime.dvd_of_dvd_pow h
    have h₂ := (dvd_pow_self (q:ℤ) (by decide : 2 ≠ 0)).trans ha
    exact prime.not_isUnit (hab.isUnit_of_dvd' h₁ ((dvd_sub_right h₁).mp h₂))
  apply sieve hab hs
  apply extract hz hpo cop classes detect hab he ram hk (equal_unit hz hpo) hr
  have ha' := map_dvd (Int.castRingHom (O K)) ha
  simp only [Int.coe_castRingHom,Int.cast_pow,Int.cast_sub,Int.cast_natCast] at ha'
  rw [quadratic,Int.cast_pow]
  convert dvd_mul_of_dvd_left ha' ((delta hz-3)*(a:O K)-(b:O K)) using 1
  ring

#print axioms equal_unit
#print axioms rule_out_axis
#print axioms rule_out_equal

end
end Proofs.Beal.VariableSlopeSieve
