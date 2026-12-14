module

public import Proofs.Beal.VariableSplitCriterion
public import Proofs.Beal.VariableRelativeClasses
import Mathlib.Tactic

/-! # Variable-prime exclusion from relative class numbers

For the two fields of index two in the joint argument, use their class
numbers relative to their common real subfield. Keep the principalization
of real norms at conductor p separate. This changes no slope or local
rank assumption.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitCriterion

open NumberField VariableMultiples VariableRealFactor
open VariableSieveCriterion (Branches)
open VariableTwoSubfields (B branchTests minusNumerator fixedAtQ)
open VariableRelativeClasses (numerator)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
variable (C : VariableSomeCriterion.Certificate p q) (cover : Coverage C)

include C cover in
/-- The real norm criterion is an independent input. The field models
can be chosen to match the arithmetic certificates. -/
theorem excluded_of_relative_parts (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsCyclotomicExtension {p*q} ℚ E] {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K]
    (sieve : Branches (IsCyclotomicExtension.zeta_spec p ℚ K) q)
    (real : ¬ q ∣ numerator (F (B E C.range)) (F E))
    (minus : ¬ q ∣ minusNumerator (B E C.range))
    (norm : NormClasses q K) : Excluded p q := by
  intro a b c nz prim
  exact excluded_of_minus C cover E sieve
    (VariableRelativeClasses.no_inverted E C.range ho.out
      (hq.out.coprime_iff_not_dvd.mpr real) (hq.out.coprime_iff_not_dvd.mpr minus))
    norm nz prim

omit ho in
/-- The former absolute real test implies both new real tests. The
relative minus test is identical in the two criteria. -/
theorem relative_inputs_of_subfields
    (full : ¬ q ∣ classNumber (F (CyclotomicField (p*q) ℚ))) :
    (¬ q ∣ numerator (F (fixedAtQ C.range)) (F (CyclotomicField (p*q) ℚ))) ∧
    (¬ q ∣ classNumber (F (CyclotomicField p ℚ))) := by
  let K := CyclotomicField p ℚ
  let E := CyclotomicField (p*q) ℚ
  let _ : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let _ : IsCyclotomicExtension {p*q} ℚ E := CyclotomicField.isCyclotomicExtension (p*q) ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p,rfl,C.range.odd⟩
  let _ := IsCyclotomicExtension.Rat.isCMField E (S := {p*q})
    ⟨p*q,rfl,C.range.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  let f := VariableAwayFields.embed E (IsCyclotomicExtension.zeta_spec p ℚ K)
    (VariableAwayFields.z_primitive E C.range)
  let _ : Algebra K E := f.toAlgebra
  have real := hq.out.coprime_iff_not_dvd.mpr full
  exact ⟨hq.out.coprime_iff_not_dvd.mp (VariableRelativeClasses.real_of_full E C.range real),
    hq.out.coprime_iff_not_dvd.mp (VariableTwoSubfields.real_class_coprime K E
      (VariableTransfer.degree_coprime C.range.ne.symm) real)⟩

variable (sieve : branchTests p q)
    (real : ¬ q ∣ numerator (F (fixedAtQ C.range)) (F (CyclotomicField (p*q) ℚ)))
    (minus : ¬ q ∣ minusNumerator (fixedAtQ C.range))
include C cover sieve real minus

/-- Signed exclusion using only principalization of the required norms
at conductor p, alongside the two relative class tests. -/
theorem excluded_of_relative_norm (norm : NormClasses q (CyclotomicField p ℚ)) : Excluded p q := by
  let _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let _ : IsCyclotomicExtension {p*q} ℚ (CyclotomicField (p*q) ℚ) :=
    CyclotomicField.isCyclotomicExtension (p*q) ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField p ℚ) (S := {p}) ⟨p,rfl,C.range.odd⟩
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField (p*q) ℚ) (S := {p*q})
    ⟨p*q,rfl,C.range.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  intro a b c nz prim
  exact excluded_of_relative_parts C cover (CyclotomicField (p*q) ℚ) (K := CyclotomicField p ℚ)
    sieve real minus norm nz prim

variable (conductor : ¬ q ∣ classNumber (F (CyclotomicField p ℚ)))
include conductor

/-- Signed exclusion using three class numbers, two taken relatively. -/
theorem excluded_of_relative : Excluded p q :=
  excluded_of_relative_norm C cover sieve real minus
    (NormClasses.of_real (hq.out.coprime_iff_not_dvd.mpr conductor))

/-- All three placements of multiples of the exponents. -/
theorem beal_of_relative {A B D x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hd : D ≠ 0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z))
    (eq : A^x + B^y = D^z) : 1 < Finset.gcd {A, B, D} id :=
  multiples (excluded_of_relative C cover sieve real minus conductor)
    (hp.out.odd_of_ne_two C.range.odd.ne') ha hb hd sig eq

#print axioms excluded_of_relative_parts
#print axioms relative_inputs_of_subfields
#print axioms excluded_of_relative_norm
#print axioms excluded_of_relative
#print axioms beal_of_relative

end
end Proofs.Beal.VariableSplitCriterion
