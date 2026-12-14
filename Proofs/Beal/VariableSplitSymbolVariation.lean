module

public import Proofs.Beal.VariableSplitSymbolJetBound
import Mathlib.Tactic

/-! # Quadratic variation of an alternating log jet

Keep two Taylor terms in the relative changes F and G. The exact
derivative of the remaining error has three factors of positive
weight. This still gives two digits after division by the degree.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolVariation
open VariableSplitSymbolJets VariableSplitSymbolJetBound PowerSeries
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

def B (v w : ℤ) (f g : S) : S := f * D g - g * D f + 2*w*f - 2*v*g
def R (f f' F : S) : S := 2*(f'-f) - 2*F + F^2
def Q (f g F G : S) : S := 2*(f*G-g*F) - f*G^2 + g*F^2

structure Change (p h N : ℕ) (f f' F : S) : Prop where
  old : Bound p 0 N 0 (D f)
  new : Bound p 0 N 0 (D f')
  old_zero : At p 0 (coeff 0 f)
  remainder : At p 2 (coeff 0 (R f f' F))
  positive : Bound p h N 1 F
  logarithm : (1+F)*(D f'-D f) = D F

structure Compatible (v w : ℤ) (f g F G : S) : Prop where
  first : F*(D g + w) = G*(D f + v)
  second : F*D G - G*D F = F^2*(D g + w) - G^2*(D f + v)

variable {p h m N : ℕ} {f f' F g g' G : S} {v w : ℤ}

/-- A, B' are the two original entries after clearing their common
power of T. The third equality differentiates the second one after
removing the Euler derivative of the common factor. -/
theorem compatibility {A B' : S} (n : B' ≠ 0)
    (e : A*(D f + v)+B'*(D g+w) = 0) (a : A*F+B'*G = 0)
    (b : A*(D F + F*(D f+v))+B'*(D G + G*(D g+w)) = 0) :
    Compatible v w f g F G := by
  have first : F*(D g+w) = G*(D f+v) := by
    apply mul_left_cancel₀ n
    linear_combination F * e - (D f+v)*a
  refine ⟨first,?_⟩
  apply mul_left_cancel₀ n
  linear_combination F*b - (D F+F*(D f+v))*a - B'*(F+G)*first

theorem remainder_derivative (hf : (1+F)*(D f'-D f) = D F) :
    D (R f f' F) = 2*F^2*(D f'-D f) := by
  rw [R,D_add,D_sub,D_mul,D_mul,D_sub,D_two,D_sq,←hf]
  ring

/-- Exact variation, retaining all terms of weight two or higher. -/
theorem variation (e : Compatible v w f g F G)
    (hf : (1+F)*(D f'-D f) = D F) (hg : (1+G)*(D g'-D g) = D G) :
    2*(B v w f' g' - B v w f g) - D (Q f g F G) =
      f*D (R g g' G) - g*D (R f f' F) + R f f' F*(D g'+2*w) - R g g' G*(D f'+2*v)
        - F^2*(D g'-D g) + G^2*(D f'-D f) + 2*F*G*((D f'-D f)-(D g'-D g)) := by
  simp only [B,Q,R,D_add,D_sub,D_mul,D_sq,D_two]
  linear_combination 4*e.first + 2*e.second + 2*F*hg - 2*G*hf

namespace Change
variable (c : Change p h N f f' F)
include c

theorem derivative [Fact p.Prime] : Bound p h N 1 (D f'-D f) := by
  have e : D f'-D f = D F - F*(D f'-D f) := by rw [←c.logarithm]; ring
  rw [e]
  exact c.positive.deriv.sub (c.positive.prod (c.new.sub c.old).weighted (by decide))

theorem error (j : Window p h m N) : Bound p h N 2 (R f f' F) := by
  have : Fact p.Prime := ⟨j.prime⟩
  apply j.integrate _ c.remainder
  rw [remainder_derivative c.logarithm]
  exact (c.positive.sq.twice).prod c.derivative (by decide)

theorem bounds (j : Window p h m N) : Bound p 0 N (-1) f ∧ Bound p h N 0 f :=
  j.log_bounds c.old c.old_zero
end Change

theorem variation_bound (j : Window p h m N)
    (c : Change p h N f f' F) (d : Change p h N g g' G) (e : Compatible v w f g F G) :
    Bound p h N 2 (2*(B v w f' g'-B v w f g) - D (Q f g F G)) := by
  have : Fact p.Prime := ⟨j.prime⟩
  have fv := (Bound.integer v (p:=p) (N:=N) (h:=h)).twice
  have gw := (Bound.integer w (p:=p) (N:=N) (h:=h)).twice
  have er := c.error j
  have es := d.error j
  have a : Bound p h N 2 (f*D (R g g' G) - g*D (R f f' F)) :=
    ((c.bounds j).2.prod es.deriv (by decide)).sub
      ((d.bounds j).2.prod er.deriv (by decide))
  have b := er.prod (d.new.weighted.add gw) (t:=2) (by decide)
  have t := es.prod (c.new.weighted.add fv) (t:=2) (by decide)
  have u := c.positive.sq.prod d.derivative (t:=2) (by decide)
  have z := d.positive.sq.prod c.derivative (t:=2) (by decide)
  have l := (c.positive.twice.mul d.positive).prod (c.derivative.sub d.derivative)
    (t:=2) (by decide)
  rw [variation e c.logarithm d.logarithm]
  exact (((((a.add b).sub t).sub u).add z).add l)

#print axioms compatibility
#print axioms variation
#print axioms Change.error
#print axioms variation_bound
end
end Proofs.Beal.VariableSplitSymbolVariation
