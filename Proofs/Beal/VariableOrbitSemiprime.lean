module

public import Proofs.Beal.VariableOrbitFormula
public import Proofs.Beal.VariableOrbitParity
import Mathlib.Tactic

/-! # Class number via two finite products at a semiprime conductor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSemiprime
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset NumberField VariableOrbitUnits VariableOrbitParity
open VariableOrbitDistribution (correctedLog)
open scoped Classical
variable {N p q : ℕ} [NeZero N] [hp : Fact p.Prime] [hq : Fact q.Prime]

omit [NeZero N] in
theorem totient (h : N=p*q) (hne : p≠q) : N.totient=(p-1)*(q-1) := by
  rw [h,Nat.totient_mul ((Nat.coprime_primes hp.out hq.out).mpr hne),
    Nat.totient_prime hp.out,Nat.totient_prime hq.out]

theorem discriminant (h : N=p*q) (hne : p≠q) :
    (discr (E N)).natAbs = p^((p-1)*(q-1)-(q-1))*q^((p-1)*(q-1)-(p-1)) := by
  have pp := Nat.sub_pos_of_lt hp.out.one_lt
  have pq := Nat.sub_pos_of_lt hq.out.one_lt
  have factors : N.primeFactors = {p,q} := by
    rw [h,Nat.primeFactors_mul hp.out.ne_zero hq.out.ne_zero,
      hp.out.primeFactors,hq.out.primeFactors,Finset.singleton_union]
  rw [IsCyclotomicExtension.Rat.natAbs_discr N (E N),totient h hne,
    factors,prod_insert (by simpa),prod_singleton,Nat.mul_div_right _ pp,Nat.mul_div_left _ pq,
    h,mul_pow]
  apply Nat.div_eq_of_eq_mul_left (mul_pos (pow_pos hp.out.pos _) (pow_pos hq.out.pos _))
  rw [mul_mul_mul_comm,←pow_add,←pow_add,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ pp),
    Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ pq)]

theorem residue (h : N=p*q) (hne : p≠q) (hN : 2<N) :
    Real.sqrt |(discr (E N) : ℝ)| * dedekindZeta_residue (E N) =
      Real.pi^(N.totient/2) * (∏ χ ∈ oddChars N, ‖primitiveBernoulli χ‖) *
        (∏ χ ∈ evenChars N, ‖primitiveLog χ‖) := by
  rw [← Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast,discriminant h hne,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,totient h hne]
  exact VariableOrbitParity.residue h hne hN

open Polynomial in
theorem integral (h : N=p*q) (hne : p≠q) (hN : 2<N) {F : ℤ[X]} (valid : Valid N F)
    (R C : ℕ)
    (odd : (∏ χ ∈ oddChars N, ‖primitiveBernoulli χ‖) =
      (R:ℝ)*2^((p-1)*(q-1)/2)/VariableOrbitFormula.count N)
    (corr : (∏ χ ∈ evenChars N, ‖correctedLog F χ‖) =
      (C:ℝ)*(∏ χ ∈ evenChars N, ‖primitiveLog χ‖)) :
    C * classNumber (E N) = (p-1)*(q-1)/2 * R * (orbitUnits valid).index := by
  have res := residue h hne hN
  rw [odd,←totient h hne] at res
  rw [←totient h hne]
  exact VariableOrbitFormula.integral hN valid R C _ res corr

#print axioms discriminant
#print axioms residue
#print axioms integral

end
end Proofs.Beal.VariableOrbitSemiprime
