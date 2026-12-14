module

public import Proofs.Beal.VariableTwoSubfields
public import Proofs.Beal.VariableSomeCriterion
import Mathlib.Tactic

/-! # Variable-prime exclusion from two proper subfield tests

The arithmetic inputs are the real class number at conductor pq and
the relative class numerator for the field fixed by inversion at q.
There is no further class-number test on the conductor p field and
no upper bound on the valuation of the full class number at pq.
-/

@[expose] public section
namespace Proofs.Beal

open NumberField VariableMultiples VariableRealFactor VariableTwoSubfields
open VariableSieveCriterion (Branches)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

namespace VariableTwoSubfields

/-- Concrete fixed field of the involution fixing the p-th roots
and inverting the q-th roots. -/
abbrev fixedAtQ (h : VariableAwayFields.Range p q) :
    IntermediateField ℚ (CyclotomicField (p*q) ℚ) := by
  let _ : IsCyclotomicExtension {p*q} ℚ (CyclotomicField (p*q) ℚ) :=
    CyclotomicField.isCyclotomicExtension (p*q) ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField (p*q) ℚ) (S := {p*q})
    ⟨p*q,rfl,h.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  exact B (CyclotomicField (p*q) ℚ) h

/-- The branch tests only need to hold at the canonical p-th root
in the chosen cyclotomic field. -/
abbrev branchTests (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop := by
  let _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  exact Branches (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)) q

end VariableTwoSubfields

namespace VariableSomeCriterion.Certificate

variable [ho : Fact (Odd q)] (C : VariableSomeCriterion.Certificate p q)
    (even : Even (orderOf (q : ZMod p)))
include C even

/-- The two-subfield test with arbitrary models for the cyclotomic fields. -/
theorem excluded_of_parts (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsCyclotomicExtension {p*q} ℚ E] {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K]
    (sieve : Branches (IsCyclotomicExtension.zeta_spec p ℚ K) q)
    (real : ¬ q ∣ classNumber (F E))
    (minus : ¬ q ∣ minusNumerator (B E C.range)) : Excluded p q := by
  have hc := hq.out.coprime_iff_not_dvd.mpr real
  intro a b c nz prim
  exact C.excluded_of_minus even E sieve
    (no_inverted_of_minus E C.range ho.out hc (hq.out.coprime_iff_not_dvd.mpr minus))
    (norm_classes E C.range hc K) nz prim

variable (sieve : branchTests p q)
    (real : ¬ q ∣ classNumber (F (CyclotomicField (p*q) ℚ)))
    (minus : ¬ q ∣ minusNumerator (fixedAtQ C.range))
include sieve real minus

/-- Signed nonzero primitive exclusion for the two-subfield criterion. -/
theorem excluded_of_subfields : Excluded p q := by
  let _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let _ : IsCyclotomicExtension {p*q} ℚ (CyclotomicField (p*q) ℚ) :=
    CyclotomicField.isCyclotomicExtension (p*q) ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField p ℚ) (S := {p}) ⟨p,rfl,C.range.odd⟩
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField (p*q) ℚ) (S := {p*q})
    ⟨p*q,rfl,C.range.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  intro a b c nz prim
  exact C.excluded_of_parts even (CyclotomicField (p*q) ℚ) (K := CyclotomicField p ℚ)
    sieve real minus nz prim

/-- All three placements of multiples of the exponents. -/
theorem beal_of_subfields {A B D x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hd : D ≠ 0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z))
    (eq : A^x + B^y = D^z) : 1 < Finset.gcd {A, B, D} id :=
  multiples (C.excluded_of_subfields even sieve real minus)
    (hp.out.odd_of_ne_two C.range.odd.ne') ha hb hd sig eq

#print axioms excluded_of_parts
#print axioms excluded_of_subfields
#print axioms beal_of_subfields

end VariableSomeCriterion.Certificate
end
end Proofs.Beal
