module

public import Proofs.Beal.Variable497Bernoulli
import Mathlib.Tactic

/-! # The odd numerator at conductor 497 is real

Negating the two character coordinates preserves the primitive
conductor and permutes the 210 odd characters. It conjugates every
summand, including the imprimitive characters of conductors 7 and 71.
-/

@[expose] public section
namespace Proofs.Beal.Variable497Reality
open Variable497Bernoulli Variable497Parity Polynomial Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

private def opposite (i : Index) : Index :=
  ⟨35*((6-(pair i).1.val)%6) + ((70-(pair i).2.val)%70)/2, by omega⟩

private theorem table : ∀ i : Index, opposite (opposite i) = i ∧
    level (pair (opposite i)) = level (pair i) ∧
    6 ∣ (pair i).1.val + (pair (opposite i)).1.val ∧
    70 ∣ (pair i).2.val + (pair (opposite i)).2.val := by decide +kernel

private theorem flip_power (i : Index) (a : ℕ) :
    conj (characterRoot ^ exponent (pair i) a) =
      characterRoot ^ exponent (pair (opposite i)) a := by
  obtain ⟨_,_,⟨m,hm⟩,⟨n,hn⟩⟩ := table i
  have periodic (k : ℕ) : characterRoot^(k%210) = characterRoot^k := by
    rw [root_order.eq_orderOf,pow_mod_orderOf]
  rw [exponent,exponent,periodic,periodic,map_pow,
    ← Complex.inv_eq_conj (root_order.norm'_eq_one (by decide)),inv_pow]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add]
  have e :
      35*(pair i).1.val*log7 a + 3*(pair i).2.val*log71 a +
      (35*(pair (opposite i)).1.val*log7 a + 3*(pair (opposite i)).2.val*log71 a) =
        210*(m*log7 a+n*log71 a) := by
    linear_combination 35 * log7 a * hm + 3 * log71 a * hn
  rw [e,pow_mul,root_order.pow_eq_one,one_pow]

private theorem flip_factor (i : Index) :
    conj (aeval characterRoot (factor i)) = aeval characterRoot (factor (opposite i)) := by
  rw [evaluate,evaluate,(table i).2.1,map_sum]
  apply sum_congr rfl
  intro a _
  split <;> simp only [map_mul,map_natCast,map_zero,flip_power]

theorem real_num : conj (aeval characterRoot num) = aeval characterRoot num := by
  let e : Index ≃ Index := ⟨opposite,opposite,fun i => (table i).1,fun i => (table i).1⟩
  rw [num,map_prod,map_prod]
  exact Fintype.prod_equiv e _ _ flip_factor

theorem square : (‖aeval characterRoot num‖ : ℂ)^2 = (aeval characterRoot num)^2 := by
  rw [← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,real_num,sq]

#print axioms real_num
#print axioms square

end
end Proofs.Beal.Variable497Reality
