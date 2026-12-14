module

public import Proofs.Beal.VariableSlope
import all Proofs.Beal.VariableSlope
import Mathlib.Tactic

/-! # Keep the exceptional slopes with their exact scalar values

A local failure need only be handled on the branch that forces it.
The last example shows why replacing q² by q³ in the scalar tests
would discard a genuine solution of the local equations.
-/

@[expose] public section
namespace Proofs.Beal.VariableScalarLift
open VariableSlope
noncomputable section

variable {p q : ℕ} [hq : Fact q.Prime]

def AxisException (p q : ℕ) : Prop := (p : ZMod (q^2))^(q-1) = 1

def EqualException (p q e : ℕ) : Prop :=
  ((2 : ZMod (q^2))^(p-1)*((p : ZMod (q^2))^e)^p)^(q-1) = 1

private theorem axis {x z v : ZMod (q^2)} (awayP : ¬ q ∣ p)
    (hx : red q x ≠ 0) (hc : x^p = z^q)
    (hs : x = (p : ZMod (q^2))^(q-1)*v^q) : AxisException p q := by
  have hpq : red q (p : ZMod (q^2)) ≠ 0 := by rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]; exact awayP
  have h : (p : ZMod (q^2))*x = ((p : ZMod (q^2))*v)^q := by
    simpa using sum_power (p:=p) (e:=1) (by simpa using hs)
  by_contra no
  apply preserve hpq no awayP
  exact quotient (by rw [map_pow]; exact pow_ne_zero _ hx)
    (by rw [map_pow]; exact pow_ne_zero _ hpq) hc
    (z:=((p : ZMod (q^2))*v)^p) (by rw [← mul_pow,h,← pow_mul,Nat.mul_comm,pow_mul])

private theorem diagonal {x z v : ZMod (q^2)} {e : ℕ}
    (hl : 2 < q) (awayP : ¬ q ∣ p)
    (hx : red q x ≠ 0) (hc : x^p+x^p = z^q)
    (hs : x+x = (p : ZMod (q^2))^((q-1)*e)*v^q) : EqualException p q e := by
  have hpq : red q (p : ZMod (q^2)) ≠ 0 := by rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]; exact awayP
  have hp : p ≠ 0 := fun h => awayP (h ▸ dvd_zero _)
  have h := sum_power hs
  let t := (2 : ZMod (q^2))^(p-1)*((p : ZMod (q^2))^e)^p
  have hn : red q (x^p+x^p) ≠ 0 := by
    rw [← two_mul,map_mul,map_pow]
    exact mul_ne_zero (two_red hl) (pow_ne_zero p hx)
  have ht' : red q t ≠ 0 := by
    unfold t
    rw [map_mul, map_pow, map_pow,map_pow]
    exact mul_ne_zero (pow_ne_zero _ (two_red hl)) (pow_ne_zero _ (pow_ne_zero _ hpq))
  have r : t * (x^p+x^p) = (((p : ZMod (q^2))^e*v)^p)^q := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,← h,← two_mul,← two_mul,mul_pow,mul_pow]
    rw [show (2 : ZMod (q^2))^p = 2^(p-1)*2 by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp)]]
    unfold t
    ring
  have bad := quotient hn ht' hc r
  exact bad

theorem residue_branches {x y z v : ZMod (q^2)} {e : ℕ}
    (hl : 2 < q) (awayP : ¬ q ∣ p)
    (hp : (q : ZMod (q^2))*x ≠ 0 ∨ (q : ZMod (q^2))*y ≠ 0)
    (he : e = 0 ∨ e = 1) (heq : x^p + y^p = z^q)
    (hs : x+y = (p : ZMod (q^2))^((q-1)*e)*v^q)
    (hf : crossDifference q x y = 0) :
    (e = 1 ∧ x*y = 0 ∧ AxisException p q) ∨
    (x = y ∧ EqualException p q e) ∨
    (e = 0 ∧ x*y = 0 ∧ (q : ZMod (q^2))*v ≠ 0) ∨
    (x+y = 0 ∧ (q : ZMod (q^2))*v = 0 ∧ (q : ZMod (q^2))*(x*y) ≠ 0) := by
  have hpn : p ≠ 0 := fun h => awayP (h ▸ dvd_zero _)
  have h := slope (hq.out.odd_of_ne_two hl.ne') hp hf
  have hpq : red q (p : ZMod (q^2)) ≠ 0 := by rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]; exact awayP
  have hv := away hpq hs
  simp only [ne_eq,red_zero] at hp ⊢
  rcases h with rfl | rfl | rfl | hneg
  · simp only [map_zero, not_true_eq_false, false_or, zero_add,
      zero_pow hpn] at hp hv heq hs
    rcases he with rfl|rfl
    · exact .inr (.inr (.inl ⟨rfl,zero_mul _,mt hv.mpr hp⟩))
    · exact .inl ⟨rfl,zero_mul _,axis awayP hp heq (by simpa using hs)⟩
  · simp only [map_zero, not_true_eq_false, or_false, add_zero,
      zero_pow hpn] at hp hv heq hs
    rcases he with rfl|rfl
    · exact .inr (.inr (.inl ⟨rfl,mul_zero _,mt hv.mpr hp⟩))
    · exact .inl ⟨rfl,mul_zero _,axis awayP hp heq (by simpa using hs)⟩
  · exact .inr (.inl ⟨rfl, diagonal hl awayP (or_self_iff.mp hp) heq hs⟩)
  · right; right
    refine Or.inr ⟨hneg,hv.mp (by rw [hneg,map_zero]),?_⟩
    rw [eq_neg_of_add_eq_zero_right hneg] at hp ⊢
    have hx : red q x ≠ 0 := by simpa using hp
    rw [map_mul,map_neg]
    exact mul_ne_zero hx (neg_ne_zero.mpr hx)

/-- Four alternatives without any non-Wieferich assumption. -/
theorem integer_branches {a b c u : ℤ} {e : ℕ}
    (hl : 2 < q) (awayP : ¬ q ∣ p)
    (hab : IsCoprime a b) (he : e = 0 ∨ e = 1)
    (heq : a^p + b^p = c^q) (hs : a+b = (p : ℤ)^((q-1)*e)*u^q)
    (hf : crossDifference q (a : ZMod (q^2)) b = 0) :
    (e = 1 ∧ (q : ℤ)^2 ∣ a*b ∧ AxisException p q) ∨
    ((q : ℤ)^2 ∣ a-b ∧ EqualException p q e) ∨
    (e = 0 ∧ (q : ℤ)^2 ∣ a*b ∧ ¬ (q : ℤ) ∣ u) ∨
    ((q : ℤ)^2 ∣ a+b ∧ (q : ℤ) ∣ u ∧ ¬ (q : ℤ) ∣ a*b) := by
  have hp : (q : ZMod (q^2))*(a : ZMod (q^2)) ≠ 0 ∨ (q : ZMod (q^2))*(b : ZMod (q^2)) ≠ 0 := by
    have h : IsCoprime (a : ZMod q) (b : ZMod q) := hab.intCast
    simpa only [ne_eq, red_zero, map_intCast] using h.ne_zero_or_ne_zero
  have eq := congrArg (fun t : ℤ => (t : ZMod (q^2))) heq
  have sum := congrArg (fun t : ℤ => (t : ZMod (q^2))) hs
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at eq sum
  have h := residue_branches hl awayP hp he eq sum hf
  rw [← Int.cast_mul, ← Int.cast_add, ← sub_eq_zero (a := (a : ZMod (q^2))) (b := (b : ZMod (q^2))), ← Int.cast_sub] at h
  simpa only [ne_eq, red_zero, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_pow] using h

/-- The third scalar changes at 343, although the original equation and
both factors still admit a compatible unit solution there. -/
theorem local343 :
    ((2:ZMod 343)^10 * 11^11)^6 = 246 ∧
    (326:ZMod 343)^11 + 326^11 = 130^7 ∧
    (326:ZMod 343) + 326 = 11^6 * 1^7 ∧
    (326:ZMod 343)^10 = 11 * 43^7 ∧
    (130:ZMod 343) = 11 * 1 * 43 ∧
    (7:ZMod 343)*326 ≠ 0 := by decide +kernel

#print axioms integer_branches
#print axioms local343

end
end Proofs.Beal.VariableScalarLift
