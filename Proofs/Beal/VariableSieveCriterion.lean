module

public import Proofs.Beal.VariableAwayCriterion
public import Proofs.Beal.VariableUnitBoundary
import Mathlib.Tactic

/-! # Branch obstructions in either prime order

The diagonal and axis conditions can be supplied by sieves. The unit
matrix already forces q coprime to p−1. The field-theoretic hypothesis on
the primes is exactly even order of q modulo p.
-/

@[expose] public section
namespace Proofs.Beal.VariableSieveCriterion

open NumberField VariableMultiples VariableRealFactor VariableSlopeSieve
open VariableScalarLift
open VariableDiagonalSieve (DiagonalSieve)
open VariableJointCriterion (Inverts)
open VariableAwayCriterion (Certificate)
noncomputable section

set_option maxHeartbeats 1200000
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] {z : K} (hz : IsPrimitiveRoot z p)

/-- Each branch only needs an obstruction if its scalar permits that branch. -/
structure Branches (q : ℕ) : Prop where
  axis : AxisException p q → RamifiedSieve hz q 1
  diagonal : EqualException p q 0 → DiagonalSieve hz q
  ramified : EqualException p q 1 → RamifiedSieve hz q (4-delta hz)

omit hq in
/-- The all-sieve version does not require testing any scalar. -/
theorem of_sieves (axis : RamifiedSieve hz q 1) (diagonal : DiagonalSieve hz q)
    (ramified : RamifiedSieve hz q (4-delta hz)) : Branches hz q :=
  ⟨fun _ => axis, fun _ => diagonal, fun _ => ramified⟩

theorem of_scalar (hl : 2 < q) (ht : VariableSlope.ScalarTests p q) : Branches hz q := by
  have t := VariableAwayCriterion.of_scalar hz hl ht
  exact ⟨t.axis,t.diagonal,t.ramified⟩

theorem inverts_iff_even (h : VariableAwayFields.Range p q) :
    Inverts p q ↔ Even (orderOf (q : ZMod p)) := by
  constructor
  · rintro ⟨n,_,div⟩
    have eq : (q : ZMod p)^n = -1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at div
      exact eq_neg_of_add_eq_zero_left div
    by_contra no
    have odd := Nat.not_even_iff_odd.mp no
    have u : (-1 : ZMod p) = 1 := by
      calc
        _ = (-1 : ZMod p) ^ orderOf (q : ZMod p) := odd.neg_one_pow.symm
        _ = 1 := by rw [← eq,pow_right_comm,pow_orderOf_eq_one,one_pow]
    have two : ((2 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_ofNat, ← one_add_one_eq_two]
      exact (congrArg (fun x : ZMod p => x + 1) u.symm).trans (neg_add_cancel _)
    exact Nat.not_dvd_of_pos_of_lt (by decide) h.odd ((ZMod.natCast_eq_zero_iff _ _).mp two)
  · rintro ⟨n,hn⟩
    have cop := (Nat.coprime_primes hq.out hp.out).mpr h.ne
    have pos := orderOf_pos (ZMod.unitOfCoprime q cop)
    rw [← orderOf_units, ZMod.coe_unitOfCoprime] at pos
    exact ⟨n,by omega,VariableWitt.half_order q (by omega) (by omega)⟩

variable [ho : Fact (Odd q)] (C : Certificate p q)

private theorem large : 2 < q := by
  have := hq.out.two_le
  obtain ⟨k,hk⟩ := ho.out
  omega

include hz C in
theorem necessary [IsCMField K] [IsCyclotomicExtension {p} ℚ K] :
    q.Coprime (p-1) := by
  exact VariableUnitBoundary.coprime hz C.range.ne large
    (VariableFoldedMatrix.unit_detection C.range.ne C.range.odd large C.real)

include C in
theorem extend [IsCMField K] [IsCyclotomicExtension {p} ℚ K] (h : Branches hz q) :
    VariableDiagonalSieve.Tests hz q :=
  ⟨necessary hz C,h.diagonal,h.axis,h.ramified⟩

include C in
theorem excluded (even : Even (orderOf (q : ZMod p)))
    (sieve : ∀ {B : Type} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
      [IsCMField B] {v : B}, (hv : IsPrimitiveRoot v p) → Branches hv q)
    (classes : ¬ q ∣ classNumber (CyclotomicField (p*q) ℚ)) :
    Excluded p q :=
  C.excluded ((inverts_iff_even C.range).mpr even) (fun hv => extend hv C (sieve hv)) classes

include C in
theorem excluded_of_minus (even : Even (orderOf (q : ZMod p)))
    (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsCyclotomicExtension {p*q} ℚ E] {B : Type*} [Field B] [NumberField B] [IsCMField B]
    [IsCyclotomicExtension {p} ℚ B]
    (sieve : Branches (IsCyclotomicExtension.zeta_spec p ℚ B) q)
    (minus : VariableDetection.NoInvertedClasses q (VariableAwayFields.j E C.range))
    (norm : NormClasses q B) : Excluded p q :=
  C.excluded_of_minus ((inverts_iff_even C.range).mpr even) E (extend _ C sieve) minus norm

#print axioms of_sieves
#print axioms of_scalar
#print axioms inverts_iff_even
#print axioms necessary
#print axioms excluded_of_minus
#print axioms excluded
end
end Proofs.Beal.VariableSieveCriterion
