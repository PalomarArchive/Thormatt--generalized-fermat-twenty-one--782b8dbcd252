module

public import Proofs.Beal.VariableCriterion
public import Proofs.Beal.VariableRootAction
public import Proofs.Beal.VariableClassAction
public import Proofs.Beal.VariableFreeAction
import Mathlib.Tactic

/-! # An order-dependent class number test for the family criterion

For any two-power d = 2^(r+1) dividing p−1, let m be the order
of q modulo d. An inverted class of order q forces q^m to divide
the full class number, by counting the orbits of a root of inversion.
The test on the real field of conductor p is separate.
-/

@[expose] public section
namespace Proofs.Beal

open NumberField VariableDetection VariableRealFactor VariableMultiples
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]

namespace VariableValuation

variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]

theorem no_inverted (h : q < p) (hd : 2^(r+1) ∣ p-1)
    (classes : ¬ q ^ orderOf (q : ZMod (2^(r+1))) ∣ classNumber E) :
    NoInvertedClasses q (VariableFields.j E h) := by
  obtain ⟨σ,hσ⟩ := VariableRootAction.root E h hd
  intro I killed inverted
  by_contra ne
  apply classes
  have eq := VariableClassAction.action_inverted E (VariableFields.j E h) I inverted
  rw [←hσ, map_pow] at eq
  simpa only [Nat.card_eq_fintype_card,classNumber] using
    VariableFreeAction.threshold (a:=r) (VariableClassAction.action E σ) ho.out ne killed eq

/-- Here a nonzero inverted class would force at least four factors of eleven. -/
theorem example_order : orderOf (11 : ZMod 16) = 4 :=
  (orderOf_eq_iff (by decide : 0 < 4)).mpr (by decide)

#print axioms no_inverted
#print axioms example_order
end VariableValuation

namespace VariableCriterion.Certificate

variable (C : VariableCriterion.Certificate p q)
    (div : 2^(r+1) ∣ p-1)
    (classes : ¬ q ^ orderOf (q : ZMod (2^(r+1))) ∣ classNumber (CyclotomicField (p*q) ℚ))
    (real : ¬ q ∣ classNumber (F (CyclotomicField p ℚ)))
include C div classes real

/-- The permitted valuation in the full field increases with the order of q. -/
theorem excluded_of_order : Excluded p q := by
  have lt := hq.out.two_le.trans_lt C.lt
  let _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let _ : IsCyclotomicExtension {p*q} ℚ (CyclotomicField (p*q) ℚ) :=
    CyclotomicField.isCyclotomicExtension (p*q) ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField p ℚ) (S := {p}) ⟨p,rfl,lt⟩
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField (p*q) ℚ) (S := {p*q})
    ⟨p*q,rfl,lt.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  intro a b c nz prim
  exact C.excluded_of_minus (CyclotomicField (p*q) ℚ)
    (VariableValuation.no_inverted _ C.lt div classes)
    (NormClasses.of_real (K := CyclotomicField p ℚ) (hq.out.coprime_iff_not_dvd.mpr real)) nz prim

theorem beal_of_order {A B D x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hd : D ≠ 0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z))
    (eq : A^x + B^y = D^z) : 1 < Finset.gcd {A, B, D} id :=
  multiples (C.excluded_of_order div classes real)
    (hp.out.odd_of_ne_two (hq.out.two_le.trans_lt C.lt).ne') ha hb hd sig eq

#print axioms excluded_of_order
#print axioms beal_of_order

end VariableCriterion.Certificate
end
end Proofs.Beal
