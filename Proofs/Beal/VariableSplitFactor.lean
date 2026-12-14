module

public import Proofs.Beal.VariablePoint
import Mathlib.Tactic

/-! # Extracting the order of vanishing at a rational branch point

On the cover x^q = y² − d with β² = d ≠ 0, multiplication by y + β clears
the denominator for division by x at (0, β). Each step drops the multiplicity
of β in the norm by exactly one, even if the element also vanishes at (0, −β).
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFactor

open Polynomial VariableCover
noncomputable section

variable {k : Type*} [Field k] {q : ℕ} [NeZero q] {d β : k} (hβ : β ^ 2 = d)

theorem at_branch (q : ℕ) [NeZero q] (hβ : β ^ 2 = d) : (0 : k)^q = β^2-d := by
  rw [zero_pow (NeZero.ne q), hβ, sub_self]

local notation "ev" => pointEvaluation 0 β (at_branch q hβ)
local notation "N" => Algebra.norm k[X] (S := Cover q d)

theorem eval_norm (z : Cover q d) : (N z).eval β = ev z ^ q :=
  specialize_norm q (evalRingHom β) (d := d) (by simp [branchPoly, hβ]) z

include hβ in
omit [NeZero q] in
theorem split_product :
    (y q d - constMap q d β) * (y q d + constMap q d β) = x q d ^ q := by
  rw [mul_comm, ← sq_sub_sq, ← map_pow, hβ, x_pow, branchPoly, map_sub, map_pow]
  rfl

theorem extract {z : Cover q d} (zero : ev z = 0) :
    x q d ∣ z * (y q d + constMap q d β) := by
  have mem : z ∈ pointIdeal 0 β (at_branch q hβ) := zero
  rw [point_generators, map_zero, sub_zero] at mem
  obtain ⟨a, b, eq⟩ := Ideal.mem_span_pair.mp mem
  rw [← eq, add_mul, mul_assoc b, split_product hβ]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    (dvd_mul_of_dvd_right (dvd_pow_self _ (NeZero.ne q)) _)

variable [CharZero k] (ne : β ≠ 0)
include hβ ne

theorem ev_plus : ev (y q d + constMap q d β) ≠ 0 := by
  rw [map_add, ev_y, ev_const, ← two_mul]
  exact mul_ne_zero two_ne_zero ne

private theorem mult_branch : (branchPoly d).rootMultiplicity β = 1 := by
  have pos : (X + C β : k[X]).eval β ≠ 0 := by
    rw [eval_add, eval_X, eval_C, ← two_mul]
    exact mul_ne_zero two_ne_zero ne
  have nz : (X + C β : k[X]) ≠ 0 := fun eq => pos (by rw [eq, eval_zero])
  have split : branchPoly d = (X + C β) * (X - C β) := by
    rw [← sq_sub_sq, ← map_pow, hβ, branchPoly]
  rw [split, rootMultiplicity_mul (mul_ne_zero nz (X_sub_C_ne_zero β)),
    rootMultiplicity_eq_zero pos, rootMultiplicity_X_sub_C_self, zero_add]

variable [Fact (Odd q)] [IsDedekindDomain (Cover q d)]

/-- The order at the branch is exactly the root multiplicity in the norm.
Both factors that remain are units locally at (0, β). -/
theorem factor_at_order (z : Cover q d) (nz : z ≠ 0) :
    ∃ u v : Cover q d, z * v = x q d ^ ((N z).rootMultiplicity β) * u ∧
      ev u ≠ 0 ∧ ev v ≠ 0 := by
  generalize ord : (N z).rootMultiplicity β = m
  induction m using Nat.strong_induction_on generalizing z with
  | ind m ih =>
    by_cases hz : ev z = 0
    · let t := y q d + constMap q d β
      have ht : ev t ≠ 0 := ev_plus hβ ne
      have nt : t ≠ 0 := fun eq => ht (by rw [eq, map_zero])
      obtain ⟨w, hw⟩ : x q d ∣ z * t := extract hβ hz
      have np := mul_ne_zero nz nt
      have nw : w ≠ 0 := fun eq => np (by rw [hw, eq, mul_zero])
      have mt : (N t).rootMultiplicity β = 0 :=
        rootMultiplicity_eq_zero (by rw [IsRoot, eval_norm hβ]; exact pow_ne_zero _ ht)
      have nprod : N z * N t ≠ 0 := by
        rw [← map_mul]
        exact Algebra.norm_ne_zero_iff.mpr np
      have eq := congrArg N hw
      rw [map_mul, map_mul, norm_x] at eq
      have step : m = 1 + (N w).rootMultiplicity β := by
        have h := congrArg (rootMultiplicity β) eq
        rw [rootMultiplicity_mul nprod, mt, add_zero, ord,
          rootMultiplicity_mul (eq ▸ nprod), mult_branch hβ ne] at h
        exact h
      obtain ⟨u, v, e, hu, hv⟩ := ih _ (by omega : (N w).rootMultiplicity β < m) w nw rfl
      refine ⟨u, t * v, ?_, hu, by rw [map_mul]; exact mul_ne_zero ht hv⟩
      rw [← mul_assoc, hw, mul_assoc, e, step, pow_add, pow_one, mul_assoc]
    · have mt : (N z).rootMultiplicity β = 0 :=
        rootMultiplicity_eq_zero (by rw [IsRoot, eval_norm hβ]; exact pow_ne_zero _ hz)
      rw [← ord, mt, pow_zero]
      exact ⟨z, 1, by rw [one_mul, mul_one], hz, by rw [map_one]; exact one_ne_zero⟩

/-- Write a nonzero element locally as a power of x times a unit. -/
theorem factor (z : Cover q d) (nz : z ≠ 0) :
    ∃ (m : ℕ) (u v : Cover q d), z * v = x q d ^ m * u ∧ ev u ≠ 0 ∧ ev v ≠ 0 :=
  ⟨_, factor_at_order hβ ne z nz⟩

#print axioms factor_at_order
#print axioms factor

end
end Proofs.Beal.VariableSplitFactor
