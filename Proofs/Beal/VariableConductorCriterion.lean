module

public import Proofs.Beal.VariableConductorAxis
public import Proofs.Beal.VariableConductorModels
public import Proofs.Beal.VariableConductorResidue
public import Proofs.Beal.VariableRelativeCriterion
import Mathlib.Tactic

/-! # The even-order criterion when q divides p−1 exactly once

An auxiliary-prime sieve handles the positive diagonal. The axis needs
one nonzero signed character. One nonzero eliminant at infinity works
for all the remaining conductor twists at once.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorCriterion
open NumberField VariableWitt VariableCusp VariableDetection VariableRealFactor
open VariableMultiples VariableAwayJointUnits
open VariableSieveCriterion (inverts_iff_even)
open VariableAwayFields (Range)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]

structure Certificate (p q : ℕ) [Fact p.Prime] [Fact q.Prime] where
  dvd : q ∣ p-1
  exact_dvd : ¬ q^2 ∣ p-1
  sieve : VariableConductorRoots.Sieve p q
  real : VariableConductorMatrix.Certificate p q
  layers : ∀ m : ℕ, Odd m → m+2 ≤ q → Nonempty (VariableLocalRank.Layer p q m)
  axis : VariableAwayResidue.Cert
  axisLift : axis.liftCheck p q .axis
  axisCheck : VariableSomeResidue.check axis p q .axis
  ram : VariableAwayResidue.Cert
  ramLift : ram.liftCheck p q .ramified

namespace Certificate
variable (C : Certificate p q)

theorem large : 2 < q := by
  have := hq.out.two_le
  obtain ⟨g,hg⟩ := ho.out
  omega

include C in
theorem range : Range p q :=
  let h := VariableConductorRoots.smaller C.dvd
  ⟨h.ne,large.trans h⟩

include C in
theorem points (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsCyclotomicExtension {p*q} ℚ E] {B : Type*} [Field B] [NumberField B] [IsCMField B]
    [IsCyclotomicExtension {p} ℚ B]
    (minus : NoInvertedClasses q (VariableAwayFields.j E C.range)) (norm : NormClasses q B)
    {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) (eq : a^p+b^p=c^q) :
    let hv := IsCyclotomicExtension.zeta_spec p ℚ B
    (∃ P P₀, Global hv q a b .axis P P₀) ∨
      (∃ r < q, ∃ P P₀, VariableConductorPoint.Global hv q a b r P P₀) := by
  intro hv
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp nz
  have detect : VariableConductorMatrix.Detection q B :=
    VariableConductorMatrix.unit_detection (VariableConductorRoots.smaller C.dvd) large C.real
  have br := VariableConductorRoots.real_branches hv large C.dvd C.exact_dvd C.sieve
    (VariableAwayFields.minus E C.range minus) norm detect prim eq hc
  exact VariableConductorAxis.choose hv ho.out C.range.ne hab br

def EvenTests : Prop :=
  Even (orderOf (q : ZMod p)) ∧ VariableConductorResidue.check C.ram p q

include C in
theorem excluded_even (test : C.EvenTests)
    (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsCyclotomicExtension {p*q} ℚ E] {B : Type*} [Field B] [NumberField B] [IsCMField B]
    [IsCyclotomicExtension {p} ℚ B]
    (minus : NoInvertedClasses q (VariableAwayFields.j E C.range)) (norm : NormClasses q B) :
    Excluded p q := by
  obtain ⟨n,hn,hd⟩ := (inverts_iff_even C.range).mpr test.1
  obtain ⟨w,hw,_⟩ := residue_root q hn hd
  let L := GaloisField q (2*n)
  let j := iterateFrobenius L q n
  let base : Roots p L := ⟨w,hw⟩
  have neg (a : Roots p L) : j a.val = a.val⁻¹ := frobenius_inverts q a.property hd
  have hv := IsCyclotomicExtension.zeta_spec p ℚ B
  intro a b c nz prim eq
  rcases C.points E minus norm nz prim eq with ⟨P,P₀,g⟩ | ⟨r,_,P,P₀,g⟩
  · have ax := VariableSomeResidue.sound C.range.ne C.range.odd ho.out base neg
      C.axisLift C.axisCheck
    exact VariableConductorAxis.EvenOrder.exclude E C.range hv .axis base neg C.layers ax minus g
  · obtain ⟨t,ht⟩ := VariableConductorResidue.some_good base test.2
    have good := VariableConductorAssembly.test_of_eliminant C.range r ho.out t.property (neg t)
      C.dvd C.ramLift ht
    exact VariableConductorModels.exclude E C.range hv r base neg C.layers ⟨t,good⟩ minus g

#print axioms range
#print axioms points
#print axioms excluded_even
end Certificate
end
end Proofs.Beal.VariableConductorCriterion
