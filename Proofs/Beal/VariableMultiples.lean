module

public import Proofs.Beal.Elementary
import Mathlib.Tactic

/-! # Passing from a signed exclusion to exponent multiples

The terms may be permuted and each exponent may be multiplied independently.
Only the repeated exponent needs to be odd.
-/

@[expose] public section
namespace Proofs.Beal.VariableMultiples

def Excluded (p q : ℕ) : Prop :=
  ∀ {a b c : ℤ}, a*b*c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a^p + b^p ≠ c^q

variable {p q : ℕ}

private theorem common_of_signed {A B C : ℕ} (ha : A ≠ 0)
    (h : A.gcd (B.gcd C) ≠ 1) : 1 < Finset.gcd {A, B, C} id := by
  have hn : A.gcd (B.gcd C) ≠ 0 := fun e => ha ((Nat.gcd_eq_zero_iff.mp e).1)
  simpa [Finset.gcd_insert,Finset.gcd_singleton,gcd_eq_nat_gcd] using
    (show 1 < A.gcd (B.gcd C) by omega)

/-- The common-divisor conclusion in the repeated-exponent arrangement. -/
theorem common_divisor (h : Excluded p q) {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^p + B^p = C^q) : 1 < Finset.gcd {A, B, C} id := by
  apply common_of_signed ha
  intro hg
  apply h (a:=(A:ℤ)) (b:=(B:ℤ)) (c:=(C:ℤ))
  · exact_mod_cast mul_ne_zero (mul_ne_zero ha hb) hc
  · change (A.gcd B).gcd C = 1
    rwa [Nat.gcd_assoc]
  · exact_mod_cast eq

/-- The same signature with the single exponent on the left. -/
theorem common_divisor_left (h : Excluded p q) (hp : Odd p) {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^q + B^p = C^p) : 1 < Finset.gcd {A, B, C} id := by
  apply common_of_signed ha
  intro hg
  apply h (a:=(C:ℤ)) (b:=-(B:ℤ)) (c:=(A:ℤ))
  · exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hc) (neg_ne_zero.mpr
      (by exact_mod_cast hb))) (by exact_mod_cast ha)
  · rw [Int.gcd_neg]
    change (C.gcd B).gcd A = 1
    rwa [Nat.gcd_comm _ A,Nat.gcd_comm C B]
  · rw [show (-(B:ℤ))^p = -((B:ℤ)^p) from hp.neg_pow _,
      ← sub_eq_add_neg,sub_eq_iff_eq_add]
    exact_mod_cast eq.symm

/-- All exponent multiples, in all three arrangements. -/
theorem multiples (h : Excluded p q) (hp : Odd p) {A B C x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z))
    (eq : A^x + B^y = C^z) : 1 < Finset.gcd {A, B, C} id := by
  rcases sig with ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩ | ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩ |
    ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩
  · rw [Nat.mul_comm p i,Nat.mul_comm p j,Nat.mul_comm q k,pow_mul,pow_mul,pow_mul] at eq
    exact one_lt_gcd_of_pow ha (common_divisor h (pow_ne_zero i ha) (pow_ne_zero j hb)
      (pow_ne_zero k hc) eq)
  · rw [Nat.mul_comm q i,Nat.mul_comm p j,Nat.mul_comm p k,pow_mul,pow_mul,pow_mul] at eq
    exact one_lt_gcd_of_pow ha (common_divisor_left h hp (pow_ne_zero i ha) (pow_ne_zero j hb)
      (pow_ne_zero k hc) eq)
  · rw [Nat.mul_comm p i,Nat.mul_comm q j,Nat.mul_comm p k,pow_mul,pow_mul,pow_mul,
      add_comm] at eq
    rw [Finset.insert_comm]
    exact one_lt_gcd_of_pow hb (common_divisor_left h hp (pow_ne_zero j hb) (pow_ne_zero i ha)
      (pow_ne_zero k hc) eq)

#print axioms common_divisor
#print axioms common_divisor_left
#print axioms multiples

end Proofs.Beal.VariableMultiples
