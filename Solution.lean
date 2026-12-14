module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Proofs.Beal.VariableSplit77
public import Proofs.Beal.VariableSplit161
public import Proofs.Beal.VariableR203
public import Proofs.Beal.VariableR301
public import Proofs.Beal.Variable497
public import Proofs.Beal.VariableR1379
public import Proofs.Beal.VariableConductor55
public import Proofs.Beal.Variable77
public import Proofs.Beal.VariableReverse143
public import Proofs.Beal.Variable91
public import Proofs.Beal.Variable143
public import Proofs.Beal.Variable119
public import Proofs.Beal.Variable187
public import Proofs.Beal.Variable221
public import Proofs.Beal.Variable161
public import Proofs.Beal.VariableConductor253
public import Proofs.Beal.Variable203
public import Proofs.Beal.FortyOne
public import Proofs.Beal.Variable611
public import Proofs.Beal.Variable755
public import Proofs.Beal.Variable1379
public import Proofs.Beal.VariableThree119
public import Proofs.Beal.VariableMultiples

public section

/-!
# Proofs of the statements in `Challenge.lean`

Comparator checks that each theorem below has exactly the statement in `Challenge.lean` and uses only
`propext`, `Quot.sound` and `Classical.choice`. Each signed theorem is the library theorem
`Proofs.Beal.<Module>.integer_excluded`. Each Beal statement follows from it by the general lemma
`Proofs.Beal.VariableMultiples.multiples`, taking the exponents to be (p, p, q) themselves.
-/

theorem GeneralizedFermat.no_primitive_solution_7_7_11 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 7 + b ^ 7 ≠ c ^ 11 :=
  fun nz prim => Proofs.Beal.VariableSplit77.integer_excluded nz prim

theorem GeneralizedFermat.beal_7_7_11 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 7 + B ^ 7 = C ^ 11 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.VariableSplit77.integer_excluded nz prim) ⟨3, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 7, dvd_refl 7, dvd_refl 11⟩) h

theorem GeneralizedFermat.no_primitive_solution_7_7_23 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 7 + b ^ 7 ≠ c ^ 23 :=
  fun nz prim => Proofs.Beal.VariableSplit161.integer_excluded nz prim

theorem GeneralizedFermat.beal_7_7_23 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 7 + B ^ 7 = C ^ 23 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.VariableSplit161.integer_excluded nz prim) ⟨3, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 7, dvd_refl 7, dvd_refl 23⟩) h

theorem GeneralizedFermat.no_primitive_solution_7_7_29 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 7 + b ^ 7 ≠ c ^ 29 :=
  fun nz prim => Proofs.Beal.VariableR203.integer_excluded nz prim

theorem GeneralizedFermat.beal_7_7_29 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 7 + B ^ 7 = C ^ 29 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.VariableR203.integer_excluded nz prim) ⟨3, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 7, dvd_refl 7, dvd_refl 29⟩) h

theorem GeneralizedFermat.no_primitive_solution_7_7_43 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 7 + b ^ 7 ≠ c ^ 43 :=
  fun nz prim => Proofs.Beal.VariableR301.integer_excluded nz prim

theorem GeneralizedFermat.beal_7_7_43 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 7 + B ^ 7 = C ^ 43 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.VariableR301.integer_excluded nz prim) ⟨3, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 7, dvd_refl 7, dvd_refl 43⟩) h

theorem GeneralizedFermat.no_primitive_solution_7_7_71 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 7 + b ^ 7 ≠ c ^ 71 :=
  fun nz prim => Proofs.Beal.Variable497.integer_excluded nz prim

theorem GeneralizedFermat.beal_7_7_71 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 7 + B ^ 7 = C ^ 71 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.Variable497.integer_excluded nz prim) ⟨3, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 7, dvd_refl 7, dvd_refl 71⟩) h

theorem GeneralizedFermat.no_primitive_solution_7_7_197 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 7 + b ^ 7 ≠ c ^ 197 :=
  fun nz prim => Proofs.Beal.VariableR1379.integer_excluded nz prim

theorem GeneralizedFermat.beal_7_7_197 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 7 + B ^ 7 = C ^ 197 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.VariableR1379.integer_excluded nz prim) ⟨3, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 7, dvd_refl 7, dvd_refl 197⟩) h

theorem GeneralizedFermat.no_primitive_solution_11_11_5 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 11 + b ^ 11 ≠ c ^ 5 :=
  fun nz prim => Proofs.Beal.VariableConductor55.integer_excluded nz prim

theorem GeneralizedFermat.beal_11_11_5 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 11 + B ^ 11 = C ^ 5 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.VariableConductor55.integer_excluded nz prim) ⟨5, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 11, dvd_refl 11, dvd_refl 5⟩) h

theorem GeneralizedFermat.no_primitive_solution_11_11_7 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 11 + b ^ 11 ≠ c ^ 7 :=
  fun nz prim => Proofs.Beal.Variable77.integer_excluded nz prim

theorem GeneralizedFermat.beal_11_11_7 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 11 + B ^ 11 = C ^ 7 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.Variable77.integer_excluded nz prim) ⟨5, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 11, dvd_refl 11, dvd_refl 7⟩) h

theorem GeneralizedFermat.no_primitive_solution_11_11_13 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 11 + b ^ 11 ≠ c ^ 13 :=
  fun nz prim => Proofs.Beal.VariableReverse143.integer_excluded nz prim

theorem GeneralizedFermat.beal_11_11_13 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 11 + B ^ 11 = C ^ 13 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.VariableReverse143.integer_excluded nz prim) ⟨5, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 11, dvd_refl 11, dvd_refl 13⟩) h

theorem GeneralizedFermat.no_primitive_solution_13_13_7 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 13 + b ^ 13 ≠ c ^ 7 :=
  fun nz prim => Proofs.Beal.Variable91.integer_excluded nz prim

theorem GeneralizedFermat.beal_13_13_7 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 13 + B ^ 13 = C ^ 7 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.Variable91.integer_excluded nz prim) ⟨6, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 13, dvd_refl 13, dvd_refl 7⟩) h

theorem GeneralizedFermat.no_primitive_solution_13_13_11 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 13 + b ^ 13 ≠ c ^ 11 :=
  fun nz prim => Proofs.Beal.Variable143.integer_excluded nz prim

theorem GeneralizedFermat.beal_13_13_11 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 13 + B ^ 13 = C ^ 11 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.Variable143.integer_excluded nz prim) ⟨6, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 13, dvd_refl 13, dvd_refl 11⟩) h

theorem GeneralizedFermat.no_primitive_solution_17_17_7 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 17 + b ^ 17 ≠ c ^ 7 :=
  fun nz prim => Proofs.Beal.Variable119.integer_excluded nz prim

theorem GeneralizedFermat.beal_17_17_7 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 17 + B ^ 17 = C ^ 7 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.Variable119.integer_excluded nz prim) ⟨8, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 17, dvd_refl 17, dvd_refl 7⟩) h

theorem GeneralizedFermat.no_primitive_solution_17_17_11 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 17 + b ^ 17 ≠ c ^ 11 :=
  fun nz prim => Proofs.Beal.Variable187.integer_excluded nz prim

theorem GeneralizedFermat.beal_17_17_11 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 17 + B ^ 17 = C ^ 11 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.Variable187.integer_excluded nz prim) ⟨8, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 17, dvd_refl 17, dvd_refl 11⟩) h

theorem GeneralizedFermat.no_primitive_solution_17_17_13 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 17 + b ^ 17 ≠ c ^ 13 :=
  fun nz prim => Proofs.Beal.Variable221.integer_excluded nz prim

theorem GeneralizedFermat.beal_17_17_13 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 17 + B ^ 17 = C ^ 13 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.Variable221.integer_excluded nz prim) ⟨8, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 17, dvd_refl 17, dvd_refl 13⟩) h

theorem GeneralizedFermat.no_primitive_solution_23_23_7 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 23 + b ^ 23 ≠ c ^ 7 :=
  fun nz prim => Proofs.Beal.Variable161.integer_excluded nz prim

theorem GeneralizedFermat.beal_23_23_7 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 23 + B ^ 23 = C ^ 7 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.Variable161.integer_excluded nz prim) ⟨11, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 23, dvd_refl 23, dvd_refl 7⟩) h

theorem GeneralizedFermat.no_primitive_solution_23_23_11 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 23 + b ^ 23 ≠ c ^ 11 :=
  fun nz prim => Proofs.Beal.VariableConductor253.integer_excluded nz prim

theorem GeneralizedFermat.beal_23_23_11 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 23 + B ^ 23 = C ^ 11 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.VariableConductor253.integer_excluded nz prim) ⟨11, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 23, dvd_refl 23, dvd_refl 11⟩) h

theorem GeneralizedFermat.no_primitive_solution_29_29_7 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 29 + b ^ 29 ≠ c ^ 7 :=
  fun nz prim => Proofs.Beal.Variable203.integer_excluded nz prim

theorem GeneralizedFermat.beal_29_29_7 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 29 + B ^ 29 = C ^ 7 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.Variable203.integer_excluded nz prim) ⟨14, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 29, dvd_refl 29, dvd_refl 7⟩) h

theorem GeneralizedFermat.no_primitive_solution_41_41_7 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 41 + b ^ 41 ≠ c ^ 7 :=
  fun nz prim => Proofs.Beal.FortyOne.integer_excluded nz prim

theorem GeneralizedFermat.beal_41_41_7 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 41 + B ^ 41 = C ^ 7 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.FortyOne.integer_excluded nz prim) ⟨20, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 41, dvd_refl 41, dvd_refl 7⟩) h

theorem GeneralizedFermat.no_primitive_solution_47_47_13 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 47 + b ^ 47 ≠ c ^ 13 :=
  fun nz prim => Proofs.Beal.Variable611.integer_excluded nz prim

theorem GeneralizedFermat.beal_47_47_13 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 47 + B ^ 47 = C ^ 13 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.Variable611.integer_excluded nz prim) ⟨23, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 47, dvd_refl 47, dvd_refl 13⟩) h

theorem GeneralizedFermat.no_primitive_solution_151_151_5 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 151 + b ^ 151 ≠ c ^ 5 :=
  fun nz prim => Proofs.Beal.Variable755.integer_excluded nz prim

theorem GeneralizedFermat.beal_151_151_5 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 151 + B ^ 151 = C ^ 5 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.Variable755.integer_excluded nz prim) ⟨75, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 151, dvd_refl 151, dvd_refl 5⟩) h

theorem GeneralizedFermat.no_primitive_solution_197_197_7 {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 197 + b ^ 197 ≠ c ^ 7 :=
  fun nz prim => Proofs.Beal.Variable1379.integer_excluded nz prim

theorem GeneralizedFermat.beal_197_197_7 {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 197 + B ^ 197 = C ^ 7 → 1 < Finset.gcd {A, B, C} id :=
  fun ha hb hc h => Proofs.Beal.VariableMultiples.multiples
    (fun nz prim => Proofs.Beal.Variable1379.integer_excluded nz prim) ⟨98, rfl⟩ ha hb hc
    (Or.inl ⟨dvd_refl 197, dvd_refl 197, dvd_refl 7⟩) h

theorem GeneralizedFermat.no_primitive_solution_17_17_3c7 {a b c : ℤ} :
    c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 17 + b ^ 17 ≠ 3 * c ^ 7 :=
  fun hc prim => Proofs.Beal.VariableThree119.integer_excluded hc prim
