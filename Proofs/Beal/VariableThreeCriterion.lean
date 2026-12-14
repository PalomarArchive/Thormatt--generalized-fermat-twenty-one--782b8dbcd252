module

public import Proofs.Beal.VariableThreeModels
public import Proofs.Beal.VariableThreeQuotient
public import Proofs.Beal.VariableThreeReal
public import Proofs.Beal.VariableThreeResidue
public import Proofs.Beal.VariableThreeSlope
public import Proofs.Beal.VariableThreeSum
public import Proofs.Beal.VariableBranchCriterion
public import Proofs.Beal.VariableBothFrobenius
public import Proofs.Beal.VariableTwoSubfieldCriterion
import Mathlib.Tactic

/-! # A two-branch criterion at coefficient three

The two possible sum scales provide two points near infinity.
The support hypothesis ensures that multiplying the ordinate by
three preserves the global admissibility of the signed character.
-/

@[expose] public section
namespace Proofs.Beal.VariableThreeCriterion

open NumberField VariableWitt VariableCusp VariableDetection VariableRealFactor
open VariableAwayJointUnits VariableRealUnit VariableQuotient VariableTwoSubfields
open VariableJointCriterion (Inverts)
open VariableAwayFields (Range)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]

def Excluded (p q : ℕ) : Prop :=
  ∀ {a b c : ℤ}, c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a^p+b^p ≠ 3*c^q

structure Certificate (p q : ℕ) [Fact p.Prime] [Fact q.Prime] where
  range : Range p q
  inverts : Inverts p q
  hp3 : p ≠ 3
  hq3 : q ≠ 3
  support : VariableThreeSupport.AtPrime range 3
  coprime : q.Coprime (p-1)
  slope : ∀ {e : ℕ}, e=0 ∨ e=1 → VariableThreeSlope.Sound p q 3 (3*(p:ℤ)^((q-1)*e))
  real : VariableFoldedMatrix.Certificate p q
  layers : ∀ m : ℕ, Odd m → m+2 ≤ q → Nonempty (VariableLocalRank.Layer p q m)
  data : Bool → VariableThreeResidue.Cert
  lift : ∀ br, (data br).liftCheck p q br
  residue : ∀ br, (data br).check p q

namespace Certificate
variable (C : Certificate p q)
include C

theorem excluded_of_minus (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsCyclotomicExtension {p*q} ℚ E] {B : Type*} [Field B] [NumberField B] [IsCMField B]
    [IsCyclotomicExtension {p} ℚ B]
    (minus : NoInvertedClasses q (VariableAwayFields.j E C.range)) (norm : NormClasses q B) :
    Excluded p q := by
  obtain ⟨n,hn,hd⟩ := C.inverts
  obtain ⟨w,hw,_⟩ := residue_root q hn hd
  let L := GaloisField q (2*n)
  let j := iterateFrobenius L q n
  have neg (a : Roots p L) : j a.val = a.val⁻¹ := frobenius_inverts q a.property hd
  have tests (br : Bool) : ∃ a : Roots p L, VariableThreeAssembly.TestAt C.range br C.hq3 a.property (neg a) ho.out :=
    VariableThreeResidue.sound C.range.ne C.range.odd C.hq3 ho.out ⟨w,hw⟩ neg br (C.lift br) (C.residue br)
  intro a b c hc prim eq
  have hl : 2 < q := by
    have := hq.out.two_le
    obtain ⟨g,hg⟩ := ho.out
    omega
  have hv := IsCyclotomicExtension.zeta_spec p ℚ B
  have detect : UnitDetection q B :=
    VariableFoldedMatrix.unit_detection C.range.ne C.range.odd hl C.real
  have hpo := hp.out.odd_of_ne_two C.range.odd.ne'
  have cop := (Nat.coprime_primes hq.out hp.out).mpr C.range.ne
  obtain ⟨hab,e,u,v,he,hs,ram,_,_,hu,_,_⟩ :=
    VariableThreeSum.integer_factors hpo ho.out prim eq hc
  have hy := VariableThreeQuotient.quotient_power hpo C.hp3 ho.out cop hv
    (VariableAwayFields.minus E C.range minus) hab eq hc
  have cross := VariableBothFrobenius.cross_dvd hv C.range.ne C.range.odd hab hy
  obtain ⟨hdiv,hqu,hqab⟩ := C.slope he hab eq hs cross
  rcases he with rfl|rfl
  · have hp' : ¬ (p:ℤ) ∣ a+b := fun h => Nat.zero_ne_one (ram.mpr h)
    obtain ⟨m,hm⟩ := (VariableBranchCriterion.scale_of_coprime C.coprime).2
    obtain ⟨y,hQ⟩ := VariableThreeReal.unramified_root hv hpo C.hp3 cop norm detect hm hab eq hp' hdiv hqab
    simp only [mul_zero,pow_zero,mul_one] at hs
    obtain ⟨P,P₀,global⟩ := VariableThreePoint.choose_unramified hv ho.out C.range.ne C.hq3
      hu hqu hqab hs hQ
    exact VariableThreeModels.exclude E C.range C.hq3 C.support hv ⟨w,hw⟩ neg C.layers tests minus global
  · obtain ⟨y,hQ⟩ := VariableThreeReal.ramified_root hv hpo C.hp3 cop norm detect hab eq
      (ram.mp rfl) hdiv hqab
    rw [mul_one] at hs
    obtain ⟨P,P₀,global⟩ := VariableThreePoint.choose_ramified hv ho.out C.range.ne C.hq3
      hu hqu hqab hs hQ
    exact VariableThreeModels.exclude E C.range C.hq3 C.support hv ⟨w,hw⟩ neg C.layers tests minus global

theorem excluded (classes : ¬ q ∣ classNumber (CyclotomicField (p*q) ℚ)) :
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
  intro a b c hc0 prim
  exact C.excluded_of_minus (CyclotomicField (p*q) ℚ) (B := CyclotomicField p ℚ)
    (NoInvertedClasses.of_coprime _ cop)
    (NormClasses.of_full (VariableAwayFields.classNumber_coprime _ C.range cop)) hc0 prim

theorem excluded_of_subfields
    (real : ¬ q ∣ classNumber (F (CyclotomicField (p*q) ℚ)))
    (minus : ¬ q ∣ minusNumerator (fixedAtQ C.range)) : Excluded p q := by
  let _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let _ : IsCyclotomicExtension {p*q} ℚ (CyclotomicField (p*q) ℚ) :=
    CyclotomicField.isCyclotomicExtension (p*q) ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField p ℚ) (S := {p}) ⟨p,rfl,C.range.odd⟩
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField (p*q) ℚ) (S := {p*q})
    ⟨p*q,rfl,C.range.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  have hc := hq.out.coprime_iff_not_dvd.mpr real
  intro a b c hc0 prim
  exact C.excluded_of_minus (CyclotomicField (p*q) ℚ)
    (no_inverted_of_minus _ C.range ho.out hc (hq.out.coprime_iff_not_dvd.mpr minus))
    (norm_classes _ C.range hc (CyclotomicField p ℚ)) hc0 prim

#print axioms excluded_of_minus
#print axioms excluded
#print axioms excluded_of_subfields
end Certificate
end
end Proofs.Beal.VariableThreeCriterion
