module

public import Proofs.Beal.VariableSplitSymbolVariation
import Mathlib.Tactic

/-! # A finite projected primitive modulo the square of the prime

In each argument, a relative change divisible by p + X^h through
weight two has no effect on the projected primitive. The variation is
an Euler derivative of a multiple of p + X^h up to weight-two error.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetProject
open VariableSplitSymbolJets VariableSplitSymbolJetBound VariableSplitSymbolVariation
open PowerSeries
noncomputable section
set_option maxHeartbeats 1000000

def digit (p h m : ℕ) (v w : ℤ) (f g : S) : ℚ :=
  J p h m (integral (B v w f g)) / 2

structure Relative (p h N : ℕ) (F : S) : Prop where
  integral : Bound p 0 N 0 F
  difference : ∃ U : S, Bound p 0 N 0 U ∧ Bound p h N 2 (F - relation p h * U)

variable {p h m N : ℕ} {v w : ℤ} {f f' g g' F G : S}

private theorem term (j : Window p h m N)
    (hf : Bound p 0 N (-1) f ∧ Bound p h N 0 f) (r : Relative p h N G) :
    At p 2 (J p h m (f*G*(2-G))) := by
  have : Fact p.Prime := ⟨j.prime⟩
  obtain ⟨V,t,e⟩ := r.difference
  have ng := Bound.two.sub r.integral
  have tel := j.telescope ((hf.1.mul t).mul ng)
  have a := j.project ((hf.2.mul e).prod ng.weighted (t:=2) (by decide))
  rw [show f*(G-relation p h*V)*(2-G) = f*G*(2-G)-relation p h*(f*V*(2-G)) by ring,
    J_sub] at a
  simpa only [sub_add_cancel] using a.add tel

theorem project_Q (j : Window p h m N) (c : Change p h N f f' F)
    (d : Change p h N g g' G) (r : Relative p h N F) (s : Relative p h N G) :
    At p 2 (J p h m (Q f g F G)) := by
  have : Fact p.Prime := ⟨j.prime⟩
  rw [show Q f g F G = f*G*(2-G)-g*F*(2-F) by unfold Q; ring,J_sub]
  exact (term j (c.bounds j) s).sub (term j (d.bounds j) r)

theorem digit_integral (j : Window p h m N) (v w : ℤ)
    (df : Bound p 0 N 0 (D f)) (dg : Bound p 0 N 0 (D g))
    (zf : At p 0 (coeff 0 f)) (zg : At p 0 (coeff 0 g)) :
    At p 0 (digit p h m v w f g) := by
  have : Fact p.Prime := ⟨j.prime⟩
  have hf := (j.log_bounds df zf).2
  have hg := (j.log_bounds dg zg).2
  have a := (hf.mul dg.weighted).sub (hg.mul df.weighted)
  have b := (Bound.integer w).twice.mul hf
  have t := (Bound.integer v).twice.mul hg
  have hl := j.low
  have hh := j.high
  have hr := j.ram
  apply recover (n:=2) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  rw [digit,Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num)]
  exact j.project_integral ((a.add b).sub t)

/-- Lift independence for the finite weight projection under the
two compatibility equations and the filtered change conditions. -/
theorem invariant (j : Window p h m N) (c : Change p h N f f' F)
    (d : Change p h N g g' G) (e : Compatible v w f g F G)
    (r : Relative p h N F) (s : Relative p h N G) :
    At p 2 (digit p h m v w f' g' - digit p h m v w f g) := by
  have : Fact p.Prime := ⟨j.prime⟩
  have a := j.project_integral (variation_bound j c d e)
  rw [integral_sub,J_sub,integral_two,J_two,integral_sub,J_sub,j.integral_D] at a
  have b := a.add (project_Q j c d r s)
  rw [sub_add_cancel] at b
  have hl := j.low
  have hh := j.high
  have hr := j.ram
  apply recover (n:=4) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  rw [digit,digit,Nat.cast_ofNat]
  convert b using 1
  ring

#print axioms project_Q
#print axioms digit_integral
#print axioms invariant
end
end Proofs.Beal.VariableSplitSymbolJetProject
