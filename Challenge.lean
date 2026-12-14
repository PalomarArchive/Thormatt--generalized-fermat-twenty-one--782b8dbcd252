module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat

public section

/-!
# Twenty-one cases of the generalized Fermat equation a^p + b^p = c^q

This is the file a reader should audit. It uses only natural-number and integer arithmetic, `Finset.gcd`
and `Int.gcd`, with no definitions from the proof development.

For each pair (p, q) there are two statements.
- `beal_p_p_q` is the Beal conjecture as stated in Google DeepMind's formal-conjectures
  (`BealConjecture.bealConjecture`) with the exponents fixed to (p, p, q).
- `no_primitive_solution_p_p_q` is the stronger signed theorem. It rules out every nonzero primitive
  integer solution, whatever the signs.

`no_primitive_solution_17_17_3c7` is not a Beal statement: it concerns a^17 + b^17 = 3c^7.
-/

/-- **Beal for (p, p, q) = (7, 7, 11).** -/
theorem GeneralizedFermat.beal_7_7_11 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 7 + B ^ 7 = C ^ 11 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^7 + b^7 = c^11.** -/
theorem GeneralizedFermat.no_primitive_solution_7_7_11 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 7 + b ^ 7 ≠ c ^ 11 := by
  sorry

/-- **Beal for (p, p, q) = (7, 7, 23).** -/
theorem GeneralizedFermat.beal_7_7_23 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 7 + B ^ 7 = C ^ 23 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^7 + b^7 = c^23.** -/
theorem GeneralizedFermat.no_primitive_solution_7_7_23 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 7 + b ^ 7 ≠ c ^ 23 := by
  sorry

/-- **Beal for (p, p, q) = (7, 7, 29).** -/
theorem GeneralizedFermat.beal_7_7_29 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 7 + B ^ 7 = C ^ 29 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^7 + b^7 = c^29.** -/
theorem GeneralizedFermat.no_primitive_solution_7_7_29 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 7 + b ^ 7 ≠ c ^ 29 := by
  sorry

/-- **Beal for (p, p, q) = (7, 7, 43).** -/
theorem GeneralizedFermat.beal_7_7_43 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 7 + B ^ 7 = C ^ 43 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^7 + b^7 = c^43.** -/
theorem GeneralizedFermat.no_primitive_solution_7_7_43 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 7 + b ^ 7 ≠ c ^ 43 := by
  sorry

/-- **Beal for (p, p, q) = (7, 7, 71).** -/
theorem GeneralizedFermat.beal_7_7_71 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 7 + B ^ 7 = C ^ 71 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^7 + b^7 = c^71.** -/
theorem GeneralizedFermat.no_primitive_solution_7_7_71 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 7 + b ^ 7 ≠ c ^ 71 := by
  sorry

/-- **Beal for (p, p, q) = (7, 7, 197).** -/
theorem GeneralizedFermat.beal_7_7_197 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 7 + B ^ 7 = C ^ 197 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^7 + b^7 = c^197.** -/
theorem GeneralizedFermat.no_primitive_solution_7_7_197 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 7 + b ^ 7 ≠ c ^ 197 := by
  sorry

/-- **Beal for (p, p, q) = (11, 11, 5).** -/
theorem GeneralizedFermat.beal_11_11_5 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 11 + B ^ 11 = C ^ 5 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^11 + b^11 = c^5.** -/
theorem GeneralizedFermat.no_primitive_solution_11_11_5 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 11 + b ^ 11 ≠ c ^ 5 := by
  sorry

/-- **Beal for (p, p, q) = (11, 11, 7).** -/
theorem GeneralizedFermat.beal_11_11_7 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 11 + B ^ 11 = C ^ 7 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^11 + b^11 = c^7.** -/
theorem GeneralizedFermat.no_primitive_solution_11_11_7 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 11 + b ^ 11 ≠ c ^ 7 := by
  sorry

/-- **Beal for (p, p, q) = (11, 11, 13).** -/
theorem GeneralizedFermat.beal_11_11_13 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 11 + B ^ 11 = C ^ 13 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^11 + b^11 = c^13.** -/
theorem GeneralizedFermat.no_primitive_solution_11_11_13 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 11 + b ^ 11 ≠ c ^ 13 := by
  sorry

/-- **Beal for (p, p, q) = (13, 13, 7).** -/
theorem GeneralizedFermat.beal_13_13_7 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 13 + B ^ 13 = C ^ 7 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^13 + b^13 = c^7.** -/
theorem GeneralizedFermat.no_primitive_solution_13_13_7 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 13 + b ^ 13 ≠ c ^ 7 := by
  sorry

/-- **Beal for (p, p, q) = (13, 13, 11).** -/
theorem GeneralizedFermat.beal_13_13_11 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 13 + B ^ 13 = C ^ 11 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^13 + b^13 = c^11.** -/
theorem GeneralizedFermat.no_primitive_solution_13_13_11 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 13 + b ^ 13 ≠ c ^ 11 := by
  sorry

/-- **Beal for (p, p, q) = (17, 17, 7).** -/
theorem GeneralizedFermat.beal_17_17_7 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 17 + B ^ 17 = C ^ 7 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^17 + b^17 = c^7.** -/
theorem GeneralizedFermat.no_primitive_solution_17_17_7 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 17 + b ^ 17 ≠ c ^ 7 := by
  sorry

/-- **Beal for (p, p, q) = (17, 17, 11).** -/
theorem GeneralizedFermat.beal_17_17_11 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 17 + B ^ 17 = C ^ 11 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^17 + b^17 = c^11.** -/
theorem GeneralizedFermat.no_primitive_solution_17_17_11 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 17 + b ^ 17 ≠ c ^ 11 := by
  sorry

/-- **Beal for (p, p, q) = (17, 17, 13).** -/
theorem GeneralizedFermat.beal_17_17_13 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 17 + B ^ 17 = C ^ 13 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^17 + b^17 = c^13.** -/
theorem GeneralizedFermat.no_primitive_solution_17_17_13 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 17 + b ^ 17 ≠ c ^ 13 := by
  sorry

/-- **Beal for (p, p, q) = (23, 23, 7).** -/
theorem GeneralizedFermat.beal_23_23_7 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 23 + B ^ 23 = C ^ 7 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^23 + b^23 = c^7.** -/
theorem GeneralizedFermat.no_primitive_solution_23_23_7 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 23 + b ^ 23 ≠ c ^ 7 := by
  sorry

/-- **Beal for (p, p, q) = (23, 23, 11).** -/
theorem GeneralizedFermat.beal_23_23_11 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 23 + B ^ 23 = C ^ 11 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^23 + b^23 = c^11.** -/
theorem GeneralizedFermat.no_primitive_solution_23_23_11 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 23 + b ^ 23 ≠ c ^ 11 := by
  sorry

/-- **Beal for (p, p, q) = (29, 29, 7).** -/
theorem GeneralizedFermat.beal_29_29_7 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 29 + B ^ 29 = C ^ 7 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^29 + b^29 = c^7.** -/
theorem GeneralizedFermat.no_primitive_solution_29_29_7 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 29 + b ^ 29 ≠ c ^ 7 := by
  sorry

/-- **Beal for (p, p, q) = (41, 41, 7).** -/
theorem GeneralizedFermat.beal_41_41_7 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 41 + B ^ 41 = C ^ 7 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^41 + b^41 = c^7.** -/
theorem GeneralizedFermat.no_primitive_solution_41_41_7 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 41 + b ^ 41 ≠ c ^ 7 := by
  sorry

/-- **Beal for (p, p, q) = (47, 47, 13).** -/
theorem GeneralizedFermat.beal_47_47_13 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 47 + B ^ 47 = C ^ 13 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^47 + b^47 = c^13.** -/
theorem GeneralizedFermat.no_primitive_solution_47_47_13 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 47 + b ^ 47 ≠ c ^ 13 := by
  sorry

/-- **Beal for (p, p, q) = (151, 151, 5).** -/
theorem GeneralizedFermat.beal_151_151_5 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 151 + B ^ 151 = C ^ 5 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^151 + b^151 = c^5.** -/
theorem GeneralizedFermat.no_primitive_solution_151_151_5 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 151 + b ^ 151 ≠ c ^ 5 := by
  sorry

/-- **Beal for (p, p, q) = (197, 197, 7).** -/
theorem GeneralizedFermat.beal_197_197_7 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 197 + B ^ 197 = C ^ 7 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions of a^197 + b^197 = c^7.** -/
theorem GeneralizedFermat.no_primitive_solution_197_197_7 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 197 + b ^ 197 ≠ c ^ 7 := by
  sorry

/-- **No primitive solutions of a^17 + b^17 = 3c^7** (c ≠ 0). -/
theorem GeneralizedFermat.no_primitive_solution_17_17_3c7 {a b c : ℤ} :
    c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 17 + b ^ 17 ≠ 3 * c ^ 7 := by
  sorry
