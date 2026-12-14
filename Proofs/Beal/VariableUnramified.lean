module

public import Proofs.Beal.VariableProbe
public import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic

/-! # Detecting the first digit after a change of field

A finite extension of degree prime to q reflects q-th powers by the
norm. Integral closure then supplies the root in the coefficient ring.
No Frobenius lift or system of representatives enters the test.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp
open Polynomial
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

variable {R K : Type*} [CommRing R] [Field K] {π : R →+* K}
variable {q g n m r : ℕ}
open VariableCover

theorem descend_power {F L : Type*} [Field F] [Field L] [Algebra F L]
    (hq : 0<q) (cop : (Module.finrank F L).Coprime q)
    {a : F} {b : L} (h : algebraMap F L a = b^q) : ∃ c : F, a = c^q := by
  by_cases ha : a=0
  · exact ⟨0,by rw [ha,zero_pow hq.ne']⟩
  let n := Module.finrank F L
  have eq : a^n = Algebra.norm F b ^ q := by
    simpa only [Algebra.norm_algebraMap,map_pow] using congrArg (Algebra.norm F) h
  have bez : (n:ℤ)*n.gcdA q+(q:ℤ)*n.gcdB q=1 := by
    have h' := Nat.gcd_eq_gcd_ab n q
    rw [show n.gcd q=1 from cop] at h'
    exact h'.symm
  refine ⟨(Algebra.norm F b)^n.gcdA q * a^n.gcdB q,?_⟩
  rw [mul_pow,← zpow_natCast,← zpow_mul, mul_comm (n.gcdA q),zpow_mul,
      zpow_natCast,← eq,← zpow_natCast a n,← zpow_mul,← zpow_natCast,← zpow_mul,
      mul_comm (n.gcdB q),← zpow_add₀ ha,bez,zpow_one]

variable [IsDomain R] [CharZero R] [Fact q.Prime] [CharP K q]

theorem trivial_digit (ker : ∀ r, π r=0 ↔ (q:R) ∣ r)
    (odd : Odd q) {a v : R} (h : 1+q*a=v^q) : π a=0 := by
  have e := congrArg π h
  simp only [map_add,map_one,map_mul,map_natCast,CharP.cast_eq_zero K q,zero_mul,add_zero,
    map_pow] at e
  have z : π (v-1) = 0 := by
    apply (pow_eq_zero_iff odd.pos.ne').mp
    rw [map_sub,map_one,sub_pow_char,←e,one_pow,sub_self]
  obtain ⟨w,hw⟩ := (ker _).mp z
  obtain ⟨t,ht⟩ := odd_step odd (1:R) w (show 1 ≤ 1 by decide)
  rw [pow_one,show (1:R)+q*w=v by linear_combination -hw,one_pow,one_pow,one_mul] at ht
  apply (ker _).mpr
  refine ⟨w+q*t,?_⟩
  apply mul_left_cancel₀ (show (q:R)≠0 from Nat.cast_ne_zero.mpr odd.pos.ne')
  linear_combination h + ht

variable {F L : Type*} [Field F] [Field L] [IsIntegrallyClosed R] [Algebra R F]
  [IsFractionRing R F] [Algebra F L]

theorem Reads.detect (ker : ∀ r, π r=0 ↔ (q:R) ∣ r) (odd : Odd q)
    (cop : (Module.finrank F L).Coprime q)
    {a : K} (h : Reads q π ((algebraMap F L).comp (algebraMap R F)) 1 a) : a=0 := by
  obtain ⟨w,z,hz,hz',rfl⟩ := h
  obtain ⟨v,hv⟩ := (QuotientGroup.eq_one_iff _).mp hz'
  have eq : algebraMap F L (algebraMap R F (1+q*w)) = (v:L)^q := by
    rw [← RingHom.comp_apply,← hz,← Units.val_pow_eq_pow_val,show v^q=z from hv]
  obtain ⟨c,hc⟩ := descend_power odd.pos cop eq
  have hi : IsIntegral R (c^q) := by rw [←hc]; exact isIntegral_algebraMap
  obtain ⟨t,ht⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow odd.pos hi
  have E : 1+q*w=t^q := IsFractionRing.injective R F (by rw [map_pow,ht,hc])
  rw [trivial_digit ker odd E,neg_zero]

#print axioms descend_power
#print axioms trivial_digit
#print axioms Reads.detect
end
end Proofs.Beal.VariableCusp
