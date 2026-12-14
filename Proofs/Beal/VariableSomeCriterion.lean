module

public import Proofs.Beal.VariableSomeModels
public import Proofs.Beal.VariableSomeResidue
public import Proofs.Beal.VariableSieveCriterion
import Mathlib.Tactic

/-! # The variable-prime criterion with one successful place per branch

An obstruction element in the cyclotomic residue algebra need only be
nonzero. It need not be a unit and different branches may use different
places. Unit detection still uses every embedding.
-/

@[expose] public section
namespace Proofs.Beal.VariableSomeCriterion

open NumberField VariableWitt VariableCusp VariableDetection VariableRealFactor
open VariableMultiples VariableAwayJointUnits VariableRealUnit VariableQuotient
open VariableSubstitution VariableSlopeSieve
open VariableJointCriterion (Inverts)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
open VariableAwayFields (Range)
open VariableSieveCriterion (Branches inverts_iff_even)
variable [ho : Fact (Odd q)]

structure Certificate (p q : ℕ) [Fact p.Prime] [Fact q.Prime] where
  range : Range p q
  slope : VariableAwaySlope.Sound p q
  real : VariableFoldedMatrix.Certificate p q
  layers : ∀ m : ℕ, Odd m → m+2 ≤ q → Nonempty (VariableLocalRank.Layer p q m)
  data : Branch → VariableAwayResidue.Cert
  lift : ∀ br, (data br).liftCheck p q br
  residue : ∀ br, VariableSomeResidue.check (data br) p q br


/-- Every old inverse witness implies the new nonvanishing test. -/
def of_all (C : VariableAwayCriterion.Certificate p q) (inv : Inverts p q) : Certificate p q where
  range := C.range
  slope := C.slope
  real := C.real
  layers := C.layers
  data := C.data
  lift := C.lift
  residue br := by
    obtain ⟨n,hn,hd⟩ := inv
    obtain ⟨w,hw,_⟩ := residue_root q hn hd
    exact VariableSomeResidue.of_inverse (L := GaloisField q (2*n)) ⟨w,hw⟩ (C.residue br)

namespace Certificate
variable (C : Certificate p q) (even : Even (orderOf (q : ZMod p)))
include C even

theorem excluded_of_minus (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsCyclotomicExtension {p*q} ℚ E] {B : Type*} [Field B] [NumberField B] [IsCMField B]
    [IsCyclotomicExtension {p} ℚ B]
    (sieve : Branches (IsCyclotomicExtension.zeta_spec p ℚ B) q)
    (minus : NoInvertedClasses q (VariableAwayFields.j E C.range)) (norm : NormClasses q B) :
    Excluded p q := by
  obtain ⟨n,hn,hd⟩ := (inverts_iff_even C.range).mpr even
  obtain ⟨w,hw,_⟩ := residue_root q hn hd
  let L := GaloisField q (2*n)
  let j := iterateFrobenius L q n
  have neg (a : Roots p L) : j a.val = a.val⁻¹ := frobenius_inverts q a.property hd
  have tests (br : Branch) :
      ∃ a : Roots p L, VariableWeakDisk.TestAt C.range br a.property (neg a) ho.out :=
    VariableSomeResidue.sound C.range.ne C.range.odd ho.out ⟨w,hw⟩ neg (C.lift br) (C.residue br)
  intro a b c nz prim eq
  have hl : 2 < q := by
    have := hq.out.two_le
    obtain ⟨g,hg⟩ := ho.out
    omega
  have hv := IsCyclotomicExtension.zeta_spec p ℚ B
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp nz
  have detect : UnitDetection q B :=
    VariableFoldedMatrix.unit_detection C.range.ne C.range.odd hl C.real
  have branch : VariableDiagonalSieve.Tests hv q :=
    ⟨VariableUnitBoundary.coprime hv C.range.ne hl detect,
      sieve.diagonal,sieve.axis,sieve.ramified⟩
  have real := VariableAwayCriterion.real_branches hv C.range hl ⟨n,hn,hd⟩ C.slope branch (VariableAwayFields.minus E C.range minus) norm
    detect prim eq hc
  obtain ⟨br,P,P₀,global⟩ := choose_points hv hab (points hv ho.out real)
  exact VariableSomeModels.exclude E C.range hv ⟨w,hw⟩ neg C.layers tests minus global

theorem excluded
    (sieve : ∀ {B : Type} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
      [IsCMField B] {v : B}, (hv : IsPrimitiveRoot v p) → Branches hv q)
    (classes : ¬ q ∣ classNumber (CyclotomicField (p*q) ℚ)) :
    Excluded p q := by
  have lt := C.range.odd
  let _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let _ : IsCyclotomicExtension {p*q} ℚ (CyclotomicField (p*q) ℚ) :=
    CyclotomicField.isCyclotomicExtension (p*q) ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField p ℚ) (S := {p}) ⟨p,rfl,lt⟩
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField (p*q) ℚ) (S := {p*q})
    ⟨p*q,rfl,lt.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  have cop := hq.out.coprime_iff_not_dvd.mpr classes
  intro a b c nz prim
  exact C.excluded_of_minus even (CyclotomicField (p*q) ℚ) (B := CyclotomicField p ℚ)
    (sieve _) (NoInvertedClasses.of_coprime _ cop)
    (NormClasses.of_full (VariableAwayFields.classNumber_coprime _ C.range cop)) nz prim

#print axioms excluded_of_minus
#print axioms excluded
end Certificate

#print axioms of_all

end
end Proofs.Beal.VariableSomeCriterion
