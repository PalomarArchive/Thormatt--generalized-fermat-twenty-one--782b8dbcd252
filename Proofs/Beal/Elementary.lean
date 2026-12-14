module

public import Mathlib

/-!
# Beal conjecture: elementary results

`bealConjecture` is copied verbatim from google-deepmind/formal-conjectures,
`FormalConjectures/Wikipedia/BealConjecture.lean` at commit 9097e2f (2026-11-24).

* `no_solution_of_odd_of_even`: if `A`, `B` are odd and `x`, `y` are even, then
  `A ^ x + B ^ y = C ^ z` has no solution at all for `z ≥ 2`.
* `bealConjecture_of_oddPrimeOrFour`: Beal follows from the case where every
  exponent is `4` or an odd prime. This is not new as a formalization: the
  third-party project github.com/Th0rgal/beal-conjecture-lean proves a stronger
  normalization (theorem `beal_normalize`, July 2026), which Codex found in review.
* `beal_three`, `beal_four`, `no_solution_four_four_even`: signatures that follow
  from results already in Mathlib.
-/

@[expose] public section

namespace Proofs.Beal

def bealConjecture : Prop := ∀ {A B C x y z : ℕ},
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id

/-! ## Parity -/

lemma odd_mul_self_mod_four {u : ℕ} (hu : Odd u) : u * u % 4 = 1 := by
  have h : u % 4 = 1 ∨ u % 4 = 3 := by
    have := Nat.odd_iff.mp hu
    omega
  rw [Nat.mul_mod]
  rcases h with h | h <;> rw [h]

/-- Odd squares are `1 mod 4`, so `A ^ x + B ^ y ≡ 2 mod 4`, which no `C ^ z` with
`z ≥ 2` can be. No coprimality is needed. -/
theorem no_solution_of_odd_of_even {A B C x y z : ℕ}
    (hA : Odd A) (hB : Odd B) (hx : Even x) (hy : Even y) (hz : 2 ≤ z) :
    A ^ x + B ^ y ≠ C ^ z := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [pow_add, pow_add]
  have hu := odd_mul_self_mod_four (hA.pow : Odd (A ^ a))
  have hv := odd_mul_self_mod_four (hB.pow : Odd (B ^ b))
  rcases Nat.even_or_odd C with hC | hC
  · have h4 : 4 ∣ C ^ z := by
      have := (pow_dvd_pow_of_dvd (even_iff_two_dvd.mp hC) 2).trans (pow_dvd_pow C hz)
      simpa using this
    omega
  · have := Nat.odd_iff.mp (hC.pow : Odd (C ^ z))
    omega

/-! ## Reduction to exponents that are 4 or an odd prime -/

def IsOddPrimeOrFour (n : ℕ) : Prop := n = 4 ∨ (n.Prime ∧ n ≠ 2)

/-- Every `n > 2` is divisible by `4` or by an odd prime: Mathlib's
`Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt`, in the form used below. -/
lemma exists_oddPrimeOrFour_dvd {n : ℕ} (hn : 2 < n) :
    ∃ p, IsOddPrimeOrFour p ∧ p ∣ n := by
  obtain h4 | ⟨p, hp, hpn, hodd⟩ := Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt hn
  · exact ⟨4, Or.inl rfl, h4⟩
  · refine ⟨p, Or.inr ⟨hp, fun h2 => ?_⟩, hpn⟩
    subst h2
    exact absurd hodd (by decide)

/-- A prime dividing `A ^ a`, `B ^ b` and `C ^ c` divides `A`, `B` and `C`. -/
lemma one_lt_gcd_of_pow {A B C a b c : ℕ} (hA : A ≠ 0)
    (h : 1 < Finset.gcd {A ^ a, B ^ b, C ^ c} id) : 1 < Finset.gcd {A, B, C} id := by
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd h.ne'
  have base : ∀ X n, X ^ n ∈ ({A ^ a, B ^ b, C ^ c} : Finset ℕ) → p ∣ X :=
    fun X n hX => hp.dvd_of_dvd_pow (hpg.trans (Finset.gcd_dvd (f := id) hX))
  have hdvd : p ∣ Finset.gcd {A, B, C} id := by
    refine Finset.dvd_gcd fun X hX => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl
    exacts [base _ a (by simp), base _ b (by simp), base _ c (by simp)]
  have hpos : 0 < Finset.gcd {A, B, C} id :=
    Nat.pos_of_ne_zero fun h0 => hA (Finset.gcd_eq_zero_iff.mp h0 A (by simp))
  exact hp.one_lt.trans_le (Nat.le_of_dvd hpos hdvd)

/-- To prove Beal it is enough to handle exponents that are each `4` or an odd prime. -/
theorem bealConjecture_of_oddPrimeOrFour
    (H : ∀ {A B C x y z : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 →
      IsOddPrimeOrFour x → IsOddPrimeOrFour y → IsOddPrimeOrFour z →
      A ^ x + B ^ y = C ^ z → 1 < Finset.gcd {A, B, C} id) :
    bealConjecture := by
  unfold bealConjecture
  intro A B C x y z hA hB hC hx hy hz hsum
  obtain ⟨p, hp, x', rfl⟩ := exists_oddPrimeOrFour_dvd hx
  obtain ⟨q, hq, y', rfl⟩ := exists_oddPrimeOrFour_dvd hy
  obtain ⟨r, hr, z', rfl⟩ := exists_oddPrimeOrFour_dvd hz
  rw [mul_comm p, pow_mul, mul_comm q, pow_mul, mul_comm r, pow_mul] at hsum
  exact one_lt_gcd_of_pow hA
    (H (pow_ne_zero x' hA) (pow_ne_zero y' hB) (pow_ne_zero z' hC) hp hq hr hsum)

/-! ## Signatures that follow from Mathlib -/

/-- Beal for exponents `(n, n, n)` follows from Fermat's Last Theorem for `n`. -/
theorem beal_of_flt {n : ℕ} (hflt : FermatLastTheoremFor n) {A B C : ℕ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hsum : A ^ n + B ^ n = C ^ n) :
    1 < Finset.gcd {A, B, C} id :=
  absurd hsum (hflt A B C hA hB hC)

theorem beal_three {A B C : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hsum : A ^ 3 + B ^ 3 = C ^ 3) : 1 < Finset.gcd {A, B, C} id :=
  beal_of_flt fermatLastTheoremThree hA hB hC hsum

theorem beal_four {A B C : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hsum : A ^ 4 + B ^ 4 = C ^ 4) : 1 < Finset.gcd {A, B, C} id :=
  beal_of_flt fermatLastTheoremFour hA hB hC hsum

/-- `A ^ 4 + B ^ 4 = C ^ (2 * k)` has no solution in positive `A`, `B`, from Fermat's
`x ^ 4 + y ^ 4 ≠ z ^ 2`. This covers the Beal signatures `(4, 4, 2k)` for `k ≥ 2`. -/
theorem no_solution_four_four_even {A B C k : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) :
    A ^ 4 + B ^ 4 ≠ C ^ (2 * k) := by
  intro h
  rw [pow_mul'] at h
  exact not_fermat_42 (a := (A : ℤ)) (b := B) (c := ((C ^ k : ℕ) : ℤ))
    (by exact_mod_cast hA) (by exact_mod_cast hB) (by exact_mod_cast h)

end Proofs.Beal

end

#print axioms Proofs.Beal.no_solution_of_odd_of_even
#print axioms Proofs.Beal.bealConjecture_of_oddPrimeOrFour
#print axioms Proofs.Beal.beal_three
#print axioms Proofs.Beal.beal_four
#print axioms Proofs.Beal.no_solution_four_four_even
