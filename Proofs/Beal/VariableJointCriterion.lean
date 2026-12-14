module

public import Proofs.Beal.VariableJointModels
public import Proofs.Beal.VariableValuation
import Mathlib.Tactic

/-! # Exclusion with several primes above q

The matrix and polynomial certificates are unchanged. Instead of requiring
that the residue degree be p−1, it suffices that a power of q act by
inversion. This allows arbitrarily many Frobenius orbits in the tests.
The joint unit theorem itself does not use the inversion condition.
-/

@[expose] public section
namespace Proofs.Beal.VariableJointCriterion
open NumberField VariableWitt VariableCusp VariableDetection VariableRealFactor
open VariableMultiples VariableJointUnits
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]

structure Certificate (p q : ℕ) [Fact p.Prime] [Fact q.Prime] where
  lt : q < p
  scalar : VariableSlope.ScalarTests p q
  real : VariableMatrix.Certificate p q
  layers : ∀ m : ℕ, Odd m → m+2 ≤ q → Nonempty (VariableLocalRank.Layer p q m)
  data : Branch → VariableResidue.Cert
  lift : ∀ br, (data br).liftCheck p q br
  residue : ∀ br, (data br).residueCheck p q br

/-- The precise residue field condition used by the nonsplit local disk. -/
def Inverts (p q : ℕ) : Prop := ∃ n : ℕ, 0 < n ∧ p ∣ q^n+1

omit ho in
theorem inverts_of_even (lt : q < p) (even : Even (orderOf (q : ZMod p))) :
    Inverts p q := by
  obtain ⟨n,hn⟩ := even
  have cop := (Nat.coprime_primes hq.out hp.out).mpr lt.ne
  have pos := orderOf_pos (ZMod.unitOfCoprime q cop)
  rw [← orderOf_units, ZMod.coe_unitOfCoprime] at pos
  exact ⟨n, by omega, half_order q (by omega) (by omega)⟩

omit ho in
theorem inverts_iff_even (lt : q < p) :
    Inverts p q ↔ Even (orderOf (q : ZMod p)) := by
  refine ⟨?_, inverts_of_even lt⟩
  rintro ⟨n, _, div⟩
  have eq : (q : ZMod p)^n = -1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at div
    exact eq_neg_of_add_eq_zero_left div
  by_contra no
  have odd := Nat.not_even_iff_odd.mp no
  have u : (-1 : ZMod p) = 1 := by
    calc
      _ = (-1 : ZMod p) ^ orderOf (q : ZMod p) := odd.neg_one_pow.symm
      _ = 1 := by rw [← eq, pow_right_comm, pow_orderOf_eq_one, one_pow]
  have two : ((2 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two]
    exact (congrArg (fun x : ZMod p => x + 1) u.symm).trans (neg_add_cancel _)
  exact Nat.not_dvd_of_pos_of_lt (by decide) (hq.out.two_le.trans_lt lt)
    ((ZMod.natCast_eq_zero_iff _ _).mp two)

/-- Every old certificate gives all the new finite data. -/
def ofFull (C : VariableCriterion.Certificate p q) : Certificate p q :=
  ⟨C.lt, C.scalar, C.real, C.layers, C.data, C.lift, C.residue⟩

omit ho in
theorem inverts_of_full (C : VariableCriterion.Certificate p q) : Inverts p q := by
  have big := hq.out.two_le.trans_lt C.lt
  obtain ⟨n,hn⟩ := hp.out.odd_of_ne_two big.ne'
  exact ⟨n, by omega, half_order q (by omega) (C.order.trans (by omega))⟩

namespace Certificate
variable (C : Certificate p q) (inv : Inverts p q)
include C inv

theorem excluded_of_minus (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsCyclotomicExtension {p*q} ℚ E] {B : Type*} [Field B] [NumberField B] [IsCMField B]
    [IsCyclotomicExtension {p} ℚ B]
    (minus : NoInvertedClasses q (VariableFields.j E C.lt)) (norm : NormClasses q B) :
    Excluded p q := by
  obtain ⟨n,hn,hd⟩ := inv
  obtain ⟨w,hw,_⟩ := residue_root q hn hd
  let L := GaloisField q (2*n)
  let j := iterateFrobenius L q n
  have neg (a : Roots p L) : j a.val = a.val⁻¹ := frobenius_inverts q a.property hd
  have tests (a : Roots p L) : VariableModels.Tests C.lt a.property (neg a) ho.out := by
    intro br δ hδ
    exact VariableResidue.Cert.sound C.lt ho.out a.property (neg a) br δ hδ
      (C.lift br) (C.residue br)
  intro a b c nz prim
  exact VariableJointModels.integer_excluded_of_minus E C.lt
    (IsCyclotomicExtension.zeta_spec p ℚ B) ⟨w,hw⟩ neg C.layers tests minus
    C.scalar C.real norm nz prim

theorem excluded (classes : ¬q ∣ classNumber (CyclotomicField (p*q) ℚ)) :
    Excluded p q := by
  have lt := hq.out.two_le.trans_lt C.lt
  let _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let _ : IsCyclotomicExtension {p*q} ℚ (CyclotomicField (p*q) ℚ) :=
    CyclotomicField.isCyclotomicExtension (p*q) ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField p ℚ) (S := {p}) ⟨p,rfl,lt⟩
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField (p*q) ℚ) (S := {p*q})
    ⟨p*q,rfl,lt.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  have cop := hq.out.coprime_iff_not_dvd.mpr classes
  intro a b c nz prim
  exact C.excluded_of_minus inv (CyclotomicField (p*q) ℚ) (B := CyclotomicField p ℚ)
    (NoInvertedClasses.of_coprime _ cop)
    (NormClasses.of_full (VariableFields.classNumber_coprime _ C.lt cop)) nz prim

theorem beal (classes : ¬q ∣ classNumber (CyclotomicField (p*q) ℚ))
    {A B D x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hd : D ≠ 0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z))
    (eq : A^x + B^y = D^z) : 1 < Finset.gcd {A, B, D} id :=
  multiples (C.excluded inv classes) (hp.out.odd_of_ne_two (hq.out.two_le.trans_lt C.lt).ne')
    ha hb hd sig eq

variable {r : ℕ} (div : 2^(r+1) ∣ p-1)
    (classes : ¬ q ^ orderOf (q : ZMod (2^(r+1))) ∣ classNumber (CyclotomicField (p*q) ℚ))
    (real : ¬ q ∣ classNumber (F (CyclotomicField p ℚ)))
include div classes real

/-- The order in this class-number bound is taken modulo a power of two. -/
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
  exact C.excluded_of_minus inv (CyclotomicField (p*q) ℚ)
    (VariableValuation.no_inverted _ C.lt div classes)
    (NormClasses.of_real (K := CyclotomicField p ℚ) (hq.out.coprime_iff_not_dvd.mpr real)) nz prim

theorem beal_of_order {A B D x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hd : D ≠ 0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z))
    (eq : A^x + B^y = D^z) : 1 < Finset.gcd {A, B, D} id :=
  multiples (C.excluded_of_order inv div classes real)
    (hp.out.odd_of_ne_two (hq.out.two_le.trans_lt C.lt).ne') ha hb hd sig eq

#print axioms excluded_of_minus
#print axioms excluded
#print axioms beal
#print axioms excluded_of_order
#print axioms beal_of_order
end Certificate
#print axioms inverts_of_even
#print axioms inverts_iff_even
#print axioms inverts_of_full
end
end Proofs.Beal.VariableJointCriterion
