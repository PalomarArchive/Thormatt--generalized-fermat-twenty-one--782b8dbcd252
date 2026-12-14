module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-! # A degree-by-degree certificate for a resultant over a ring

The degree labels are bounds. No divisions or leading coefficient
cancellations are needed in the Euclidean recursion.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitThirdEuclid
open Polynomial
variable {R : Type*} [CommRing R]

theorem reduce {f g q r : R[X]} {n : ℕ}
    (hg : g.natDegree ≤ n+1) (hq : q.natDegree ≤ 1) (hr : r.natDegree ≤ n)
    (he : f = r + g*q) :
    resultant f g (n+2) (n+1) = g.coeff (n+1)^2 * resultant g r (n+1) n := by
  rw [resultant_comm, Nat.mul_comm (n+2) (n+1),
    (Nat.even_mul_succ_self (n+1)).neg_one_pow, one_mul, he,
    resultant_add_mul_right _ _ _ _ _ (by omega) hg,
    resultant_add_right_deg g r (n+1) n 2 hr]

theorem pad {f g : R[X]} {n : ℕ} (hm : f.coeff 14 = 1) (hg : g.natDegree ≤ n) :
    resultant f g 14 n = resultant f g 14 g.natDegree := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, hm, one_pow, one_mul]

theorem precondition {f g q r : R[X]} (hf : f.natDegree ≤ 14) (hm : f.coeff 14 = 1)
    (hg : g.natDegree ≤ 13) (hq : q.natDegree ≤ 12) (hr : r.natDegree ≤ 13)
    (he : g*X^13 = r + f*q) :
    resultant f g 14 13 * f.coeff 0 ^ 13 = resultant f r 14 13 := by
  nontriviality R
  have hp : (g*X^13).natDegree ≤ 26 :=
    natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
  calc
    _ = resultant f g 14 g.natDegree * resultant f (X^13) 14 (X^13 : R[X]).natDegree := by
      rw [pad hm hg, natDegree_X_pow, resultant_X_pow_right f 14 13 hf]
      norm_num
    _ = resultant f (g*X^13) 14 26 := by
      rw [← resultant_mul_right _ _ _ _ hf, pad hm natDegree_mul_le, pad hm hp]
    _ = _ := by
      rw [he, resultant_add_mul_right _ _ _ _ _ (by omega) hf, pad hm (by omega : r.natDegree ≤ 26),
        pad hm hr]

#print axioms reduce
#print axioms precondition
end Proofs.Beal.VariableSplitThirdEuclid
