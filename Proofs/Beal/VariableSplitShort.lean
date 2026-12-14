module

public import Proofs.Beal.VariableR1379Bernoulli
public import Proofs.Beal.VariableR1379Specialize

/-! # Grouping the mixed characters at conductor 1379

For a character nontrivial at both primes, write a = b + 197k.
The 197-part of the character is constant in k. The seven-term sum
left in each block therefore depends only on the first character
coordinate and the residue b.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitShort
open Finset Polynomial VariableR1379Bernoulli VariableR1379Parity
open VariableR1379Specialize (root place)
open VariableR1379Pair (ev A)

set_option maxRecDepth 8500
set_option maxHeartbeats 230000

def inner (u b : ℕ) : A :=
  ∑ k ∈ range 7, let a := b+197*k
    if 7 ∣ a then 0 else ((395*a/1379 : ℕ) : A) * ev root ^ ((98*u*log7 a)%588)

private theorem grouped {S : Type*} [AddCommMonoid S] (m n : ℕ) (f : ℕ → S) :
    ∑ a ∈ range (m*n), f a = ∑ b ∈ range m, ∑ k ∈ range n, f (b+m*k) := by
  rw [sum_comm]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    simp only [Nat.add_comm (m*n)]

private theorem periodic (n : ℕ) : ev root ^ (n%588) = ev root ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 588,pow_add,pow_mul,place.period,one_pow,mul_one]

private theorem separated (p : Parameter) (b k : ℕ) :
    ev root ^ exponent p (b+197*k) =
      ev root ^ ((98*p.1.val*log7 (b+197*k))%588) * ev root ^ ((3*p.2.val*log197 b)%588) := by
  have hl : log197 (b+197*k) = log197 b := by
    unfold log197
    rw [Nat.add_mul_mod_self_left]
  rw [exponent,hl,periodic,pow_add,periodic,periodic]

private theorem coprime {b : ℕ} (hb : b < 197) (k : ℕ) :
    (b+197*k).Coprime 1379 ↔ ¬ 7 ∣ b+197*k ∧ b ≠ 0 := by
  rw [show 1379 = 7*197 by decide,Nat.coprime_mul_iff_right,Nat.coprime_add_mul_left_left,
    Nat.coprime_comm,(show Nat.Prime 7 by decide).coprime_iff_not_dvd,
    Nat.coprime_comm,(show Nat.Prime 197 by decide).coprime_iff_not_dvd]
  omega

private theorem first {i : Index} (h : level (pair i) = 1379) : (pair i).1.val ≠ 0 := by
  intro he
  rw [level,ite_eq_left he] at h
  split at h <;> contradiction

private theorem weight_eq {i : Index} (h : level (pair i) = 1379) (a : ℕ) :
    weight i a = 395*a/1379 := by
  have hi : i ≠ 32 := fun e => first h (by rw [e]; decide)
  rw [weight,ite_eq_right hi,shift,ite_eq_right (first h),h]

theorem mixed (i : Index) (h : level (pair i) = 1379) :
    aeval (ev root) (factor i) = ev root ^ offset i *
      ∑ b ∈ range 197, if b=0 then 0 else
        inner (pair i).1.val b * ev root ^ ((3*(pair i).2.val*log197 b)%588) := by
  refine (evaluate _ _).trans (congrArg (ev root ^ offset i * ·) ?_)
  rw [h]
  refine (grouped 197 7 _).trans ?_
  apply sum_congr rfl
  intro b hb
  have hcop := coprime (mem_range.mp hb)
  by_cases ht : b = 0
  · rw [ite_eq_left ht]
    apply sum_eq_zero
    intro k _
    exact ite_eq_right (fun e => ((hcop k).mp e).2 ht)
  rw [ite_eq_right ht,inner,sum_mul]
  apply sum_congr rfl
  intro k _
  simp only [hcop,weight_eq h,separated]
  by_cases hd : 7 ∣ b+197*k <;> simp [hd,ht,mul_assoc]

-- A constant change of the weight disappears against the nontrivial 7-part.
private def term (u a : ℕ) : A :=
  if 7 ∣ a then 0 else ev root ^ ((98*u*log7 a)%588)

private theorem term_period (u b k : ℕ) :
    term u (b+197*k) = term u (b%7+197*k) := by
  have eq : (b+197*k)%7 = (b%7+197*k)%7 := by omega
  unfold term log7
  simp only [Nat.dvd_iff_mod_eq_zero,eq]

private theorem vanished : ∀ u : Fin 6, u.val ≠ 0 → ∀ r : Fin 7,
    ∑ k ∈ range 7, term u.val (r.val+197*k) = 0 := by decide +kernel

private theorem shifted (u b k : ℕ) (hb : b < 197) :
    (if 7 ∣ b+197*k then 0 else
      ((395*(b+197*k)/1379 : ℕ) : A) * ev root ^ ((98*u*log7 (b+197*k))%588)) =
    (if 7 ∣ b%7+197*k then 0 else
      ((395*(b%7+197*k)/1379 : ℕ) : A) * ev root ^ ((98*u*log7 (b%7+197*k))%588)) +
      ((2*(b/7) : ℕ) : A) * term u (b%7+197*k) := by
  have parts (r : ℕ) (hr : r < 197) :
      395*(r+197*k)/1379 = (2*r+395*k)/7 := by
    rw [show 1379 = 197*7 by decide,← Nat.div_div_eq_div_mul]
    exact congrArg (· / 7) (show 395*(r+197*k)/197 = 2*r+395*k by omega)
  have hw : 395*(b+197*k)/1379 = 395*(b%7+197*k)/1379 + 2*(b/7) := by
    rw [parts b hb,parts (b%7) (by omega)]
    omega
  have e (a : ℕ) :
      (if 7 ∣ a then 0 else ((395*a/1379 : ℕ) : A) * ev root ^ ((98*u*log7 a)%588)) =
      ((395*a/1379 : ℕ) : A) * term u a := by
    unfold term
    split <;> simp
  rw [e,e,term_period,hw,Nat.cast_add,add_mul]

theorem inner_short (u : Fin 6) (hu : u.val ≠ 0) {b : ℕ} (hb : b < 197) :
    inner u.val b = inner u.val (b%7) := by
  have zero : ∑ k ∈ range 7, term u.val (b%7+197*k) = 0 :=
    vanished u hu ⟨b%7,by omega⟩
  unfold inner
  simp only [fun k => shifted u.val b k hb, sum_add_distrib, ← mul_sum, zero, mul_zero, add_zero]

theorem mixed_short (i : Index) (h : level (pair i) = 1379) :
    aeval (ev root) (factor i) = ev root ^ offset i *
      ∑ b ∈ range 197, if b=0 then 0 else
        inner (pair i).1.val (b%7) * ev root ^ ((3*(pair i).2.val*log197 b)%588) := by
  refine (mixed i h).trans (congrArg (ev root ^ offset i * ·) ?_)
  apply sum_congr rfl
  intro b hb
  rw [inner_short _ (first h) (mem_range.mp hb)]

#print axioms mixed_short
#print axioms mixed
end Proofs.Beal.VariableSplitShort
