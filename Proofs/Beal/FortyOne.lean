module

public import Proofs.Beal.FortyOneDivision
public import Proofs.Beal.Elementary
import Mathlib.Tactic

/-! # The generalized Fermat equation of signature (41,41,7)

The signed theorem admits all arrangements of the three terms.
The natural-number version has the common-divisor conclusion of
`FormalConjectures/Wikipedia/BealConjecture.lean`. We also give its
consequence for multiples of the three exponents, in every order.
-/

@[expose] public section
namespace Proofs.Beal.FortyOne

/-- No primitive solution in nonzero integers. -/
theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^41 + b^41 ≠ c^7 :=
  fun eq => FortyOneFinalStep.no_solution FortyOneCusp.local_division prim eq nz

private theorem common_of_signed {A B C : ℕ} (ha : A ≠ 0)
    (h : A.gcd (B.gcd C) ≠ 1) : 1 < Finset.gcd {A, B, C} id := by
  have hn : A.gcd (B.gcd C) ≠ 0 := fun e => ha ((Nat.gcd_eq_zero_iff.mp e).1)
  simpa [Finset.gcd_insert,Finset.gcd_singleton,gcd_eq_nat_gcd] using
    (show 1 < A.gcd (B.gcd C) by omega)

/-- The (41,41,7) specialization of the Beal conjecture. -/
theorem common_divisor {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^41 + B^41 = C^7) : 1 < Finset.gcd {A, B, C} id := by
  apply common_of_signed ha
  intro hg
  apply integer_excluded (a:=(A:ℤ)) (b:=(B:ℤ)) (c:=(C:ℤ))
  · exact_mod_cast mul_ne_zero (mul_ne_zero ha hb) hc
  · change (A.gcd B).gcd C = 1
    rwa [Nat.gcd_assoc]
  · exact_mod_cast eq

/-- The same signature with the seventh power on the left. -/
theorem common_divisor_left {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^7 + B^41 = C^41) : 1 < Finset.gcd {A, B, C} id := by
  apply common_of_signed ha
  intro hg
  apply integer_excluded (a:=(C:ℤ)) (b:=-(B:ℤ)) (c:=(A:ℤ))
  · exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hc) (neg_ne_zero.mpr
      (by exact_mod_cast hb))) (by exact_mod_cast ha)
  · rw [Int.gcd_neg]
    change (C.gcd B).gcd A = 1
    rwa [Nat.gcd_comm _ A,Nat.gcd_comm C B]
  · rw [show (-(B:ℤ))^41 = -((B:ℤ)^41) from (show Odd 41 by decide).neg_pow _,
      ← sub_eq_add_neg,sub_eq_iff_eq_add]
    exact_mod_cast eq.symm

/-- All exponent multiples, in all three arrangements. -/
theorem multiples {A B C x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (sig : (41 ∣ x ∧ 41 ∣ y ∧ 7 ∣ z) ∨ (7 ∣ x ∧ 41 ∣ y ∧ 41 ∣ z) ∨
      (41 ∣ x ∧ 7 ∣ y ∧ 41 ∣ z))
    (eq : A^x + B^y = C^z) : 1 < Finset.gcd {A, B, C} id := by
  rcases sig with ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩ | ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩ |
    ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩
  · rw [Nat.mul_comm 41 i,Nat.mul_comm 41 j,Nat.mul_comm 7 k,pow_mul,pow_mul,pow_mul] at eq
    exact one_lt_gcd_of_pow ha (common_divisor (pow_ne_zero i ha) (pow_ne_zero j hb)
      (pow_ne_zero k hc) eq)
  · rw [Nat.mul_comm 7 i,Nat.mul_comm 41 j,Nat.mul_comm 41 k,pow_mul,pow_mul,pow_mul] at eq
    exact one_lt_gcd_of_pow ha (common_divisor_left (pow_ne_zero i ha) (pow_ne_zero j hb)
      (pow_ne_zero k hc) eq)
  · rw [Nat.mul_comm 41 i,Nat.mul_comm 7 j,Nat.mul_comm 41 k,pow_mul,pow_mul,pow_mul,
      add_comm] at eq
    rw [Finset.insert_comm]
    exact one_lt_gcd_of_pow hb (common_divisor_left (pow_ne_zero j hb) (pow_ne_zero i ha)
      (pow_ne_zero k hc) eq)

#print axioms integer_excluded
#print axioms common_divisor
#print axioms common_divisor_left
#print axioms multiples

end Proofs.Beal.FortyOne
