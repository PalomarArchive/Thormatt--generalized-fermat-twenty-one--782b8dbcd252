module

public import Proofs.Beal.VariableOrbitProducts
import Mathlib.Tactic

/-! # Exact odd and corrected even character products at conductor 301

Use the generators 3 modulo 7 and 3 modulo 43. Their CRT lifts are 87
and 218. For the two corrections use (1+X+X²), squared in the component
of order 43. The kernel checks below simultaneously fold all 252 rows
at period 42, with rows outside the specified parity equal to one.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301Products
open VariableOrbitProducts Finset
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2200

def log7 (a : ℕ) : ℕ := #[0,0,2,1,4,5,3][a%7]!

def log43 (a : ℕ) : ℕ :=
  #[0,0,27,1,12,25,28,35,39,2,10,30,13,32,20,26,24,38,29,19,37,36,
    15,16,40,8,17,3,5,41,11,34,9,31,23,18,14,7,4,33,22,6,21][a%43]!

theorem discrete_logs :
    (∀ a : Fin 7, a ≠ 0 → 3^(log7 a.val) % 7 = a.val) ∧
    (∀ a : Fin 43, a ≠ 0 → 3^(log43 a.val) % 43 = a.val) := by decide +kernel

def exponent (i j a : ℕ) := (7*i*log7 a+j*log43 a)%42

def level (i j : ℕ) := (if i=0 then 1 else 7)*(if j=0 then 1 else 43)

def r : ℕ := 102715071146973672971889596993435574273197302272

def evenFactor : ℕ := 158995075829540430535114752

def den : ℕ := 7^105 * 43^123
def cleared : ℕ := r * 2^125 * 7^104 * 43^122

noncomputable def num (x : ℂ) (i j : ℕ) : ℂ := numerator (level i j) (exponent i j) x

noncomputable def extra (x : ℂ) (i j : ℕ) : ℂ :=
  if level i j = 7 then 1 - x^exponent i j 43 + 42*(x^exponent i j 5 - 1)
  else if level i j = 43 then 1 - x^exponent i j 7 + 12*(x^exponent i j 29 - 1)
  else 1

def oddRow (i : Fin 6) (j : Fin 42) : Row :=
  if (i.val+j.val)%2 = 1 then terms (level i.val j.val) (exponent i.val j.val) else [(1,0)]

def evenRow (i : Fin 6) (j : Fin 42) : Row :=
  let e := exponent i.val j.val
  if (i.val+j.val)%2 = 0 then
    if level i.val j.val = 7 then [(-41,0),(-1,e 43),(42,e 5)]
    else if level i.val j.val = 43 then [(-11,0),(-1,e 7),(12,e 29)]
    else [(1,0)]
  else [(1,0)]

private def small := 2^17

private def shortened (i : Fin 6) (j : Fin 42) : Row :=
  if (i.val+j.val)%2 = 1 then dense small 42 (oddRow i j) else [(1,0)]

private theorem shorten : ∀ i j, Same small (shortened i j) (oddRow i j) := by
  decide +kernel

private def radix := 2^1792
private def pivots := [6,14,21]
private theorem pivots_ok : ∀ j ∈ pivots, 0<j ∧ j<42 := by decide

private theorem even_check : Check radix 42 pivots (table evenRow) evenFactor := by
  decide +kernel

private theorem odd_check : Check radix 42 pivots (table shortened) cleared := by
  decide +kernel

def oddLevel (i : Fin 6) (j : Fin 42) : ℕ :=
  if (i.val+j.val)%2 = 1 then level i.val j.val else 1

private theorem on_lists {n : ℕ} (f : Fin n → ℕ) :
    (∏ i : Fin n, f i) = ((List.finRange n).map f).prod := by
  rw [←List.prod_toFinset _ (List.nodup_finRange _)]
  simp

theorem denominator : (∏ i : Fin 6, ∏ j : Fin 42, oddLevel i j) = den := by
  simp_rw [on_lists]
  decide +kernel

theorem valuation :
    43^2 ∣ r ∧ ¬ 43^3 ∣ r ∧ ¬ 43 ∣ evenFactor ∧ ¬ 43 ∣ 126 := by decide +kernel

noncomputable section
variable (x : ℂ)

theorem even_row (i : Fin 6) (j : Fin 42) :
    value x (evenRow i j) =
      if (i.val+j.val)%2=0 then extra x i.val j.val else 1 := by
  simp only [evenRow,extra]
  split_ifs <;> simp [value] <;> ring

theorem odd_row (i : Fin 6) (j : Fin 42) :
    value x (oddRow i j) =
      if (i.val+j.val)%2=1 then num x i.val j.val else 1 := by
  rw [oddRow]
  split_ifs
  · exact VariableOrbitProducts.sum x _ _
  · exact VariableOrbitProducts.unit x

variable (hx : IsPrimitiveRoot x 42)
include hx

theorem even_value :
    (∏ i : Fin 6, ∏ j : Fin 42,
      if (i.val+j.val)%2=0 then extra x i.val j.val else 1) = (evenFactor : ℂ) := by
  simpa only [even_row,Int.cast_natCast] using
    rectangle radix 42 x evenRow (by decide) hx pivots_ok even_check

theorem odd_value :
    (∏ i : Fin 6, ∏ j : Fin 42,
      if (i.val+j.val)%2=1 then num x i.val j.val else 1) = (cleared : ℂ) := by
  have e (i : Fin 6) (j : Fin 42) : value x (shortened i j) = value x (oddRow i j) :=
    same small 42 x (by decide) hx.pow_eq_one (shorten i j)
  simpa only [e,odd_row,Int.cast_natCast] using
    rectangle radix 42 x shortened (by decide) hx pivots_ok odd_check

theorem even :
    (∏ i : Fin 6, ∏ j : Fin 42,
      if (i.val+j.val)%2=0 then ‖extra x i.val j.val‖ else 1) = (evenFactor : ℝ) := by
  have h := congrArg (norm : ℂ → ℝ) (even_value x hx)
  simpa only [norm_prod,apply_ite (norm : ℂ → ℝ),norm_one,Complex.norm_natCast] using h

theorem odd :
    (∏ i : Fin 6, ∏ j : Fin 42,
      if (i.val+j.val)%2=1 then ‖num x i.val j.val / (level i.val j.val : ℂ)‖ else 1) =
        (r:ℝ)*2^126/602 := by
  have h := congrArg (norm : ℂ → ℝ) (odd_value x hx)
  rw [norm_prod,Complex.norm_natCast] at h
  calc
    _ = (∏ i : Fin 6, ‖∏ j : Fin 42,
          if (i.val+j.val)%2=1 then num x i.val j.val else 1‖) /
          ((∏ i : Fin 6, ∏ j : Fin 42, oddLevel i j : ℕ):ℝ) := by
      rw [Nat.cast_prod,←prod_div_distrib]
      apply prod_congr rfl
      intro i _
      rw [norm_prod,Nat.cast_prod,←prod_div_distrib]
      apply prod_congr rfl
      intro j _
      unfold oddLevel
      split_ifs <;> simp
    _ = (cleared:ℝ)/den := by rw [h,denominator]
    _ = _ := by unfold den cleared;norm_num; ring

#print axioms discrete_logs
#print axioms valuation
#print axioms odd
#print axioms even
end
end Proofs.Beal.VariableR301Products
