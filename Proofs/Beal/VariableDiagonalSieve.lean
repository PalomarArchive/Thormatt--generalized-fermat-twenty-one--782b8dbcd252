module

public import Proofs.Beal.VariableSlopeSieve
import Mathlib.Tactic

/-! # The unramified equal slope as a simultaneous power obstruction

When the conductor does not divide the sum, the quadratic factor already
has a unit times a q-th power as its decomposition. On the equal slope
the unit class is determined by the circular unit 4−δ. Thus an obstruction
to two exact powers suffices even when the scalar test at 2 fails.
-/

@[expose] public section
namespace Proofs.Beal.VariableDiagonalSieve

open NumberField VariableScalarLift VariableRealFactor VariableRealUnit
open VariableSlopeSieve (equal_unit RamifiedSieve)
noncomputable section
set_option maxHeartbeats 900000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
variable {z : K} (hz : IsPrimitiveRoot z p)

/-- The sum and the normalized quadratic factor must be simultaneous powers. -/
def DiagonalSieve (q : ℕ) : Prop :=
  ∀ {a b u : ℤ}, IsCoprime a b → a+b = u^q →
    (∃ y : O K, quadratic hz a b = (4-delta hz)*y^q) → False

/-- Each exceptional scalar requires an obstruction only if the exception holds. -/
structure Tests (q : ℕ) : Prop where
  coprime : q.Coprime (p-1)
  diagonal : EqualException p q 0 → DiagonalSieve hz q
  axis : AxisException p q → RamifiedSieve hz q 1
  ramified : EqualException p q 1 → RamifiedSieve hz q (4-delta hz)

omit hq [IsCMField K] in
theorem of_tests (t : VariableSlopeSieve.Tests hz q) : Tests hz q :=
  ⟨t.coprime, fun ex => (t.diagonal ex).elim, t.axis, t.ramified⟩

/-- Unit detection identifies the exact unit class without any conductor scaling. -/
theorem equal_root (hpo : Odd p) (classes : NormClasses q K) (detect : UnitDetection q K)
    {a b c : ℤ} (hab : IsCoprime a b) (he : a^p+b^p=c^q) (ram : ¬ (p:ℤ) ∣ a+b)
    (ha : (q:ℤ)^2 ∣ a-b) :
    ∃ y : O K, quadratic hz a b = (4-delta hz)*y^q := by
  have hr : ¬ (q:ℤ) ∣ a^2 := by
    have prime := Nat.prime_iff_prime_int.mp hq.out
    intro h
    have h₁ := prime.dvd_of_dvd_pow h
    have h₂ := (dvd_pow_self (q:ℤ) (by decide : 2 ≠ 0)).trans ha
    exact prime.not_isUnit (hab.isUnit_of_dvd' h₁ ((dvd_sub_right h₁).mp h₂))
  have congr : (q:O K)^2 ∣ quadratic hz a b - (4-delta hz)*((a^2:ℤ):O K) := by
    have ha' := map_dvd (Int.castRingHom (O K)) ha
    simp only [Int.coe_castRingHom,Int.cast_pow,Int.cast_sub,Int.cast_natCast] at ha'
    rw [quadratic,Int.cast_pow]
    convert dvd_mul_of_dvd_left ha' ((delta hz-3)*(a:O K)-(b:O K)) using 1
    ring
  obtain ⟨v,hv⟩ := equal_unit hz hpo
  obtain ⟨ε,w,hQ⟩ := unit_representation hz hpo classes hab he (e:=0) (.inl rfl) (by simp [ram])
  rw [pow_zero,one_mul] at hQ
  rw [← hv] at congr ⊢
  have hd : (q:O K)^2 ∣ ((v⁻¹*ε : (O K)ˣ) : O K)*w^q - ((a^2:ℤ):O K) := by
    convert dvd_mul_of_dvd_right congr ((v⁻¹ : (O K)ˣ) : O K) using 1
    rw [Units.val_mul,mul_assoc,← hQ,mul_sub,← mul_assoc _ (v : O K),Units.inv_mul,one_mul]
  obtain ⟨t,ht⟩ := detect _ _ _ hr hd
  refine ⟨(t:O K)*w,?_⟩
  have e : ε = v*t^q := by rw [← ht,mul_inv_cancel_left]
  rw [hQ,e,Units.val_mul,Units.val_pow_eq_pow_val,mul_pow,mul_assoc]

/-- Exclude the unramified equal slope. Distinctness is kept in the common
interface with the two ramified tests. The extraction itself does not use it. -/
theorem rule_out_equal (sieve : DiagonalSieve hz q)
    (hpo : Odd p) (_cop : q.Coprime p) (classes : NormClasses q K)
    (detect : UnitDetection q K) {a b c u : ℤ}
    (hab : IsCoprime a b) (he : a^p+b^p=c^q) (ram : ¬ (p:ℤ) ∣ a+b)
    (hs : a+b = u^q) (ha : (q:ℤ)^2 ∣ a-b) : False :=
  sieve hab hs (equal_root hz hpo classes detect hab he ram ha)

#print axioms of_tests
#print axioms equal_root
#print axioms rule_out_equal

end
end Proofs.Beal.VariableDiagonalSieve
