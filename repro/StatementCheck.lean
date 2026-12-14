module

public import Solution

/-! Statement check, run by `repro/reproduce.sh`.

`bealConjecture` below is copied from Google DeepMind's formal-conjectures
(`FormalConjectures/Wikipedia/BealConjecture.lean`, namespace `BealConjecture`). Each theorem
`beal_conjecture.variants.p_p_q` keeps its statement word for word, with the exponents still variables,
and adds only the hypotheses x = p, y = p, z = q. It is closed by the project theorem. The axioms of
each declaration are printed below. -/

public section

namespace BealConjecture

def bealConjecture : Prop := ∀ {A B C x y z : ℕ},
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id

/-- The Beal conjecture for the exponents (7, 7, 11). -/
theorem beal_conjecture.variants.seven_seven_eleven : ∀ {A B C x y z : ℕ},
    x = 7 → y = 7 → z = 11 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_7_7_11 hA hB hC h

/-- The Beal conjecture for the exponents (7, 7, 23). -/
theorem beal_conjecture.variants.seven_seven_twenty_three : ∀ {A B C x y z : ℕ},
    x = 7 → y = 7 → z = 23 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_7_7_23 hA hB hC h

/-- The Beal conjecture for the exponents (7, 7, 29). -/
theorem beal_conjecture.variants.seven_seven_twenty_nine : ∀ {A B C x y z : ℕ},
    x = 7 → y = 7 → z = 29 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_7_7_29 hA hB hC h

/-- The Beal conjecture for the exponents (7, 7, 43). -/
theorem beal_conjecture.variants.seven_seven_forty_three : ∀ {A B C x y z : ℕ},
    x = 7 → y = 7 → z = 43 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_7_7_43 hA hB hC h

/-- The Beal conjecture for the exponents (7, 7, 71). -/
theorem beal_conjecture.variants.seven_seven_seventy_one : ∀ {A B C x y z : ℕ},
    x = 7 → y = 7 → z = 71 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_7_7_71 hA hB hC h

/-- The Beal conjecture for the exponents (7, 7, 197). -/
theorem beal_conjecture.variants.seven_seven_one_hundred_ninety_seven : ∀ {A B C x y z : ℕ},
    x = 7 → y = 7 → z = 197 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_7_7_197 hA hB hC h

/-- The Beal conjecture for the exponents (11, 11, 5). -/
theorem beal_conjecture.variants.eleven_eleven_five : ∀ {A B C x y z : ℕ},
    x = 11 → y = 11 → z = 5 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_11_11_5 hA hB hC h

/-- The Beal conjecture for the exponents (11, 11, 7). -/
theorem beal_conjecture.variants.eleven_eleven_seven : ∀ {A B C x y z : ℕ},
    x = 11 → y = 11 → z = 7 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_11_11_7 hA hB hC h

/-- The Beal conjecture for the exponents (11, 11, 13). -/
theorem beal_conjecture.variants.eleven_eleven_thirteen : ∀ {A B C x y z : ℕ},
    x = 11 → y = 11 → z = 13 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_11_11_13 hA hB hC h

/-- The Beal conjecture for the exponents (13, 13, 7). -/
theorem beal_conjecture.variants.thirteen_thirteen_seven : ∀ {A B C x y z : ℕ},
    x = 13 → y = 13 → z = 7 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_13_13_7 hA hB hC h

/-- The Beal conjecture for the exponents (13, 13, 11). -/
theorem beal_conjecture.variants.thirteen_thirteen_eleven : ∀ {A B C x y z : ℕ},
    x = 13 → y = 13 → z = 11 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_13_13_11 hA hB hC h

/-- The Beal conjecture for the exponents (17, 17, 7). -/
theorem beal_conjecture.variants.seventeen_seventeen_seven : ∀ {A B C x y z : ℕ},
    x = 17 → y = 17 → z = 7 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_17_17_7 hA hB hC h

/-- The Beal conjecture for the exponents (17, 17, 11). -/
theorem beal_conjecture.variants.seventeen_seventeen_eleven : ∀ {A B C x y z : ℕ},
    x = 17 → y = 17 → z = 11 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_17_17_11 hA hB hC h

/-- The Beal conjecture for the exponents (17, 17, 13). -/
theorem beal_conjecture.variants.seventeen_seventeen_thirteen : ∀ {A B C x y z : ℕ},
    x = 17 → y = 17 → z = 13 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_17_17_13 hA hB hC h

/-- The Beal conjecture for the exponents (23, 23, 7). -/
theorem beal_conjecture.variants.twenty_three_twenty_three_seven : ∀ {A B C x y z : ℕ},
    x = 23 → y = 23 → z = 7 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_23_23_7 hA hB hC h

/-- The Beal conjecture for the exponents (23, 23, 11). -/
theorem beal_conjecture.variants.twenty_three_twenty_three_eleven : ∀ {A B C x y z : ℕ},
    x = 23 → y = 23 → z = 11 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_23_23_11 hA hB hC h

/-- The Beal conjecture for the exponents (29, 29, 7). -/
theorem beal_conjecture.variants.twenty_nine_twenty_nine_seven : ∀ {A B C x y z : ℕ},
    x = 29 → y = 29 → z = 7 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_29_29_7 hA hB hC h

/-- The Beal conjecture for the exponents (41, 41, 7). -/
theorem beal_conjecture.variants.forty_one_forty_one_seven : ∀ {A B C x y z : ℕ},
    x = 41 → y = 41 → z = 7 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_41_41_7 hA hB hC h

/-- The Beal conjecture for the exponents (47, 47, 13). -/
theorem beal_conjecture.variants.forty_seven_forty_seven_thirteen : ∀ {A B C x y z : ℕ},
    x = 47 → y = 47 → z = 13 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_47_47_13 hA hB hC h

/-- The Beal conjecture for the exponents (151, 151, 5). -/
theorem beal_conjecture.variants.one_hundred_fifty_one_one_hundred_fifty_one_five : ∀ {A B C x y z : ℕ},
    x = 151 → y = 151 → z = 5 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_151_151_5 hA hB hC h

/-- The Beal conjecture for the exponents (197, 197, 7). -/
theorem beal_conjecture.variants.one_hundred_ninety_seven_one_hundred_ninety_seven_seven : ∀ {A B C x y z : ℕ},
    x = 197 → y = 197 → z = 7 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermat.beal_197_197_7 hA hB hC h

end BealConjecture

#print axioms GeneralizedFermat.beal_7_7_11
#print axioms GeneralizedFermat.no_primitive_solution_7_7_11
#print axioms GeneralizedFermat.beal_7_7_23
#print axioms GeneralizedFermat.no_primitive_solution_7_7_23
#print axioms GeneralizedFermat.beal_7_7_29
#print axioms GeneralizedFermat.no_primitive_solution_7_7_29
#print axioms GeneralizedFermat.beal_7_7_43
#print axioms GeneralizedFermat.no_primitive_solution_7_7_43
#print axioms GeneralizedFermat.beal_7_7_71
#print axioms GeneralizedFermat.no_primitive_solution_7_7_71
#print axioms GeneralizedFermat.beal_7_7_197
#print axioms GeneralizedFermat.no_primitive_solution_7_7_197
#print axioms GeneralizedFermat.beal_11_11_5
#print axioms GeneralizedFermat.no_primitive_solution_11_11_5
#print axioms GeneralizedFermat.beal_11_11_7
#print axioms GeneralizedFermat.no_primitive_solution_11_11_7
#print axioms GeneralizedFermat.beal_11_11_13
#print axioms GeneralizedFermat.no_primitive_solution_11_11_13
#print axioms GeneralizedFermat.beal_13_13_7
#print axioms GeneralizedFermat.no_primitive_solution_13_13_7
#print axioms GeneralizedFermat.beal_13_13_11
#print axioms GeneralizedFermat.no_primitive_solution_13_13_11
#print axioms GeneralizedFermat.beal_17_17_7
#print axioms GeneralizedFermat.no_primitive_solution_17_17_7
#print axioms GeneralizedFermat.beal_17_17_11
#print axioms GeneralizedFermat.no_primitive_solution_17_17_11
#print axioms GeneralizedFermat.beal_17_17_13
#print axioms GeneralizedFermat.no_primitive_solution_17_17_13
#print axioms GeneralizedFermat.beal_23_23_7
#print axioms GeneralizedFermat.no_primitive_solution_23_23_7
#print axioms GeneralizedFermat.beal_23_23_11
#print axioms GeneralizedFermat.no_primitive_solution_23_23_11
#print axioms GeneralizedFermat.beal_29_29_7
#print axioms GeneralizedFermat.no_primitive_solution_29_29_7
#print axioms GeneralizedFermat.beal_41_41_7
#print axioms GeneralizedFermat.no_primitive_solution_41_41_7
#print axioms GeneralizedFermat.beal_47_47_13
#print axioms GeneralizedFermat.no_primitive_solution_47_47_13
#print axioms GeneralizedFermat.beal_151_151_5
#print axioms GeneralizedFermat.no_primitive_solution_151_151_5
#print axioms GeneralizedFermat.beal_197_197_7
#print axioms GeneralizedFermat.no_primitive_solution_197_197_7
#print axioms GeneralizedFermat.no_primitive_solution_17_17_3c7
#print axioms BealConjecture.beal_conjecture.variants.seven_seven_eleven
#print axioms BealConjecture.beal_conjecture.variants.seven_seven_twenty_three
#print axioms BealConjecture.beal_conjecture.variants.seven_seven_twenty_nine
#print axioms BealConjecture.beal_conjecture.variants.seven_seven_forty_three
#print axioms BealConjecture.beal_conjecture.variants.seven_seven_seventy_one
#print axioms BealConjecture.beal_conjecture.variants.seven_seven_one_hundred_ninety_seven
#print axioms BealConjecture.beal_conjecture.variants.eleven_eleven_five
#print axioms BealConjecture.beal_conjecture.variants.eleven_eleven_seven
#print axioms BealConjecture.beal_conjecture.variants.eleven_eleven_thirteen
#print axioms BealConjecture.beal_conjecture.variants.thirteen_thirteen_seven
#print axioms BealConjecture.beal_conjecture.variants.thirteen_thirteen_eleven
#print axioms BealConjecture.beal_conjecture.variants.seventeen_seventeen_seven
#print axioms BealConjecture.beal_conjecture.variants.seventeen_seventeen_eleven
#print axioms BealConjecture.beal_conjecture.variants.seventeen_seventeen_thirteen
#print axioms BealConjecture.beal_conjecture.variants.twenty_three_twenty_three_seven
#print axioms BealConjecture.beal_conjecture.variants.twenty_three_twenty_three_eleven
#print axioms BealConjecture.beal_conjecture.variants.twenty_nine_twenty_nine_seven
#print axioms BealConjecture.beal_conjecture.variants.forty_one_forty_one_seven
#print axioms BealConjecture.beal_conjecture.variants.forty_seven_forty_seven_thirteen
#print axioms BealConjecture.beal_conjecture.variants.one_hundred_fifty_one_one_hundred_fifty_one_five
#print axioms BealConjecture.beal_conjecture.variants.one_hundred_ninety_seven_one_hundred_ninety_seven_seven
