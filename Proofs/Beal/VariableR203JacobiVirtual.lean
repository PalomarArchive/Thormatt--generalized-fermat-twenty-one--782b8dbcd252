module

public import Proofs.Beal.VariableR203JacobiPrimes
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Tactic

/-! # The weighted Jacobi sum generates a 29th power of an ideal

For each prime we obtain an exponent by a half-interval sum. We need
no ramification index since the sum itself is divisible by 29.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203JacobiVirtual

open NumberField VariableR203OrbitUnits VariableR203Jacobi VariableR203JacobiPrimes
open UniqueFactorizationMonoid
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 25000

theorem half : ∀ a : Conductor, a.val.Coprime 203 →
    29 ∣ ∑ i : Conductor, if (a*i).val < 102 then weight i else 0 := by
  apply by_rows
  intro i
  fin_cases i <;> decide +kernel

open scoped Classical in
def v (Q : Ideal O) (x : O) : ℕ := (normalizedFactors (Ideal.span {x} : Ideal O)).count Q

theorem v_mul (Q : Ideal O) {x y : O} (hx : x ≠ 0) (hy : y ≠ 0) :
    v Q (x*y) = v Q x + v Q y := by
  unfold v
  rw [←Ideal.span_singleton_mul_span_singleton, normalizedFactors_mul
    (mt Ideal.span_singleton_eq_bot.mp hx) (mt Ideal.span_singleton_eq_bot.mp hy),
    Multiset.count_add]

theorem v_pow (Q : Ideal O) (x : O) (n : ℕ) :
    v Q (x^n) = n * v Q x := by
  induction n with
  | zero => simp [v,Ideal.span_singleton_one, ← Ideal.one_eq_top]
  | succ n ih =>
      by_cases hx : x = 0
      · have hz : v Q 0 = 0 := by
          unfold v
          rw [show (Ideal.span {0} : Ideal O) = 0 from Ideal.span_singleton_eq_bot.mpr rfl,
            normalizedFactors_zero, Multiset.count_zero]
        rw [hx,zero_pow (Nat.succ_ne_zero n),hz,mul_zero]
      rw [pow_succ,v_mul Q (pow_ne_zero _ hx) hx,ih,Nat.succ_mul]

theorem v_prod (Q : Ideal O) (f : Conductor → O) (s : Finset Conductor)
    (hs : ∏ i ∈ s, f i ≠ 0) : v Q (∏ i ∈ s, f i) = ∑ i ∈ s, v Q (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using v_pow Q 1 0
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hs ⊢
    rw [v_mul Q (left_ne_zero_of_mul hs) (right_ne_zero_of_mul hs),
      ih (right_ne_zero_of_mul hs),Finset.sum_insert ha]

theorem v_away {Q : Ideal O} {x : O} (hx : x ∉ Q) : v Q x = 0 := by
  apply Multiset.count_eq_zero.mpr
  intro h
  apply hx
  rw [←Ideal.span_singleton_le_iff_mem,←Ideal.dvd_iff_le]
  exact dvd_of_mem_normalizedFactors h

theorem reverse (i : Conductor) (hi : i.val.Coprime 203) :
    J (gen^i.val) * J (gen^(-i).val) = 2437 := by
  refine pair (primitive.pow_of_coprime _ hi) ?_
  rw [← pow_add,pow_eq_pow_mod _ primitive.pow_eq_one,←ZMod.val_add,add_neg_cancel,ZMod.val_zero,pow_zero]

theorem opposite : ∀ i : Conductor, i.val.Coprime 203 →
    (-i).val.Coprime 203 ∧ (i.val < 102 → ¬ (-i).val < 102) := by decide +kernel

theorem divisible (Q : Ideal O) [Q.IsPrime] (hQ : (2437:O) ∈ Q) : 29 ∣ v Q A := by
  obtain ⟨a, ha, red⟩ := lookup_at Q hQ
  have he : v Q A = (∑ i : Conductor, if (a*i).val < 102 then weight i else 0) * v Q 2437 := by
    rw [A,v_prod Q _ _ nonzero,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [v_pow]
    by_cases hw : weight i = 0
    · simp [hw]
    have hi := weight_coprime i hw
    split_ifs with h
    · have hneg : J (gen^(-i).val) ∉ Q := by
        rw [red (-i) (opposite i hi).1,mul_neg]
        apply (opposite (a*i) _).2 h
        rw [ZMod.val_mul,ZMod.coprime_mod_iff_coprime]
        exact ha.mul_left hi
      have hn : J (gen^i.val) * J (gen^(-i).val) ≠ 0 := by rw [reverse i hi]; norm_num
      rw [←reverse i hi,v_mul Q (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),v_away hneg,add_zero]
    · rw [v_away ((red i hi).not.mpr h),mul_zero,zero_mul]
  rw [he]
  exact dvd_mul_of_dvd_left (half a ha) _

theorem ideal_power : ∃ I : Ideal O, Ideal.span {A} = I^29 := by
  classical
  let s := normalizedFactors (Ideal.span {A} : Ideal O)
  refine ⟨∏ Q ∈ s.toFinset, Q^(v Q A / 29), ?_⟩
  rw [←Finset.prod_pow]
  have eq : s.prod = Ideal.span {A} :=
    associated_iff_eq.mp (prod_normalizedFactors (mt Ideal.span_singleton_eq_bot.mp nonzero))
  calc
    _ = ∏ Q ∈ s.toFinset, Q^(s.count Q) := by
      simpa only [id_eq,Multiset.map_id',eq] using Finset.prod_multiset_map_count s id
    _ = _ := by
      refine Finset.prod_congr rfl fun Q hQ => ?_
      have hm := Multiset.mem_toFinset.mp hQ
      have h := Ideal.isPrime_of_prime (prime_of_normalized_factor Q hm)
      have hp : A ∈ Q := by
        rw [←Ideal.span_singleton_le_iff_mem,←Ideal.dvd_iff_le]
        exact dvd_of_mem_normalizedFactors hm
      have hl : (2437:O) ∈ Q := by
        have ht : (2437^84:O)^29 ∈ Q := by rw [←anti]; exact Q.mul_mem_right _ hp
        exact h.mem_of_pow_mem _ (h.mem_of_pow_mem _ ht)
      rw [←pow_mul,Nat.div_mul_cancel (divisible Q hl)]
      rfl

#print axioms ideal_power
end
end Proofs.Beal.VariableR203JacobiVirtual
