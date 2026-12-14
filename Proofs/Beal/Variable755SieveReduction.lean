module

public import Proofs.Beal.Variable755Sieve
import Mathlib.Tactic

/-! # Projective reduction at 1511

For S nonzero divide the quadratic form by S². For S zero the
coefficient of δ is −ab, nonzero by coprimality. In either case the
common scale can be discarded for nonconstant coordinates. On an axis
the fifth power of the sum parameter also detects the constant one.
-/

@[expose] public section
namespace Proofs.Beal.Variable755SieveReduction
open Variable755Sieve

variable {b : Disk} {k i j t : V} {a d s : L}

private theorem fifth {u : L} (h : u ≠ 0) : (u^5)^302 = 1 := by
  rw [←pow_mul]
  exact ZMod.pow_card_sub_one_eq_one h

private theorem normalize (hs : s ≠ 0) (r : I → L)
    (power : ∀ l, ∃ u y : L, r l * s = H b (D l) * u * y^5 ∧ u^302 = sym k i j t l) :
    Compatible k i j t ((s⁻¹)^302) (fun l => r l ^ 302 * (H b (D l)^4)^302) := by
  intro l hn
  obtain ⟨u,y,eq,hu⟩ := power l
  have nr : r l ≠ 0 := by
    intro e
    simp [e] at hn
  have nz : H b (D l) * y ≠ 0 := by
    intro e
    apply mul_ne_zero nr hs
    rw [eq]
    rcases mul_eq_zero.mp e with h | h <;> simp [h]
  have id : r l * H b (D l)^4 = s⁻¹ * u * (H b (D l) * y)^5 := by
    calc
      _ = s⁻¹ * (r l * s) * H b (D l)^4 := by rw [mul_left_comm,inv_mul_cancel₀ hs,mul_one]
      _ = _ := by rw [eq]; ring
  dsimp only
  rw [←mul_pow,id,mul_pow,fifth nz,mul_one,mul_pow,hu]

/-- Only the axis needs the sum to be a fifth power. The other two
branches allow arbitrary nonzero scaling at the auxiliary prime. -/
theorem reduce (hab : IsCoprime a d) (hs : b = .axis → ∃ u : L, a+d = u^5)
    (power : ∀ l, ∃ u y : L, (a+d)^2 - D l * (a*d) = H b (D l) * u * y^5 ∧
      u^302 = sym k i j t l) : Outcome b k i j t := by
  by_cases z : a+d = 0
  · have nd : a*d ≠ 0 := by
      intro e
      rcases mul_eq_zero.mp e with h | h
      · rw [h,zero_add] at z
        exact hab.ne_zero_or_ne_zero.elim (· h) (· z)
      · rw [h,add_zero] at z
        exact hab.ne_zero_or_ne_zero.elim (· z) (· h)
    apply Variable755Sieve.infinite (c:=((-(a*d))⁻¹)^302)
    apply normalize (neg_ne_zero.mpr nd) D
    intro l
    simpa only [z,zero_pow (by decide : 2 ≠ 0),zero_sub,mul_neg] using power l
  · apply Variable755Sieve.finite (c:=(((a+d)^2)⁻¹)^302) (x:=a/(a+d))
    · apply normalize (pow_ne_zero 2 z) (fun l => 1 - D l * (a/(a+d)*(1-a/(a+d))))
      intro l
      have e : (1-D l*(a/(a+d)*(1-a/(a+d))))*(a+d)^2 = (a+d)^2-D l*(a*d) := by
        field_simp
        ring
      rw [e]
      exact power l
    · intro hb
      obtain ⟨u,hu⟩ := hs hb
      have nu : u ≠ 0 := by
        intro e
        simp [hu,e] at z
      rw [inv_pow,pow_right_comm,hu,fifth nu,one_pow,inv_one]

#print axioms reduce

end Proofs.Beal.Variable755SieveReduction
