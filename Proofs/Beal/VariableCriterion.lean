module

public import Proofs.Beal.VariableLocalRank
public import Proofs.Beal.VariableResidue
public import Proofs.Beal.VariableModels
public import Proofs.Beal.VariableMultiples
import Mathlib.Tactic

/-! # A criterion with finite inputs at the prime q

The choice of roots, local field and embeddings is internal. In the
full-order case the scalar tests, one real-unit matrix, one matrix
per odd derivative and three polynomial certificates suffice once
the class group hypotheses have been checked.
-/

@[expose] public section
namespace Proofs.Beal.VariableCriterion
open NumberField VariableWitt VariableCusp VariableDetection VariableRealFactor
open VariableMultiples
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]

structure Certificate (p q : ℕ) [Fact p.Prime] [Fact q.Prime] where
  lt : q < p
  order : orderOf (q : ZMod p) = p - 1
  scalar : VariableSlope.ScalarTests p q
  real : VariableMatrix.Certificate p q
  layers : ∀ m : ℕ, Odd m → m+2 ≤ q → Nonempty (VariableLocalRank.Layer p q m)
  data : Branch → VariableResidue.Cert
  lift : ∀ br, (data br).liftCheck p q br
  residue : ∀ br, (data br).residueCheck p q br

namespace Certificate
variable (C : Certificate p q)
include C

omit ho in
private theorem eligible : ∃ n : ℕ, 0 < n ∧ p ∣ q^n+1 := by
  have big := hq.out.two_le.trans_lt C.lt
  obtain ⟨n,hn⟩ := hp.out.odd_of_ne_two big.ne'
  exact ⟨n, by omega, half_order q (by omega) (C.order.trans (by omega))⟩

private theorem rank {L : Type*} [Field L] [Algebra (ZMod q) L]
    {w : L} (hw : IsPrimitiveRoot w p) : VariableLocalMatrix.FullRank p q w := by
  have cop := (Nat.coprime_primes hq.out hp.out).mpr C.lt.ne
  refine VariableLocalRank.full_rank hw cop ho.out ?_ C.layers
  rw [← orderOf_units, ZMod.coe_unitOfCoprime, C.order]

private theorem tests {L : Type*} [Field L] [Finite L] [CharP L q]
    {w : L} {j : L →+* L} (hw : IsPrimitiveRoot w p) (hneg : j w=w⁻¹) :
    VariableModels.Tests C.lt hw hneg ho.out := by
  intro br δ hδ
  exact VariableResidue.Cert.sound C.lt ho.out hw hneg br δ hδ (C.lift br) (C.residue br)

/-- Only classes inverted by j and the real norm classes need to be tested. -/
theorem excluded_of_minus (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsCyclotomicExtension {p*q} ℚ E] {B : Type*} [Field B] [NumberField B] [IsCMField B]
    [IsCyclotomicExtension {p} ℚ B]
    (minus : NoInvertedClasses q (VariableFields.j E C.lt)) (norm : NormClasses q B) :
    Excluded p q := by
  obtain ⟨n,hn,hd⟩ := C.eligible
  obtain ⟨w,hw,hneg⟩ := residue_root q hn hd
  exact fun nz prim => VariableModels.integer_excluded_of_minus E C.lt hw hneg
    (IsCyclotomicExtension.zeta_spec p ℚ B) (C.rank hw) (C.tests hw hneg)
    C.scalar C.real minus norm nz prim

/-- A sufficient test involving only one class number and finite arithmetic data. -/
theorem excluded (classes : ¬q ∣ classNumber (CyclotomicField (p*q) ℚ)) :
    Excluded p q := by
  obtain ⟨n,hn,hd⟩ := C.eligible
  obtain ⟨w,hw,hneg⟩ := residue_root q hn hd
  exact fun nz prim => VariableModels.integer_excluded C.lt hw hneg
    (C.rank hw) (C.tests hw hneg) C.scalar C.real classes nz prim

theorem beal (classes : ¬q ∣ classNumber (CyclotomicField (p*q) ℚ))
    {A B D x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hd : D ≠ 0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z))
    (eq : A^x + B^y = D^z) : 1 < Finset.gcd {A, B, D} id :=
  multiples (C.excluded classes) (hp.out.odd_of_ne_two (hq.out.two_le.trans_lt C.lt).ne')
    ha hb hd sig eq

#print axioms excluded_of_minus
#print axioms excluded
#print axioms beal

end Certificate
end
end Proofs.Beal.VariableCriterion
