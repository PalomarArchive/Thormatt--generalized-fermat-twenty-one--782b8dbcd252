module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

/-! # Rational branches at the prime q

The first two coefficients of the cross product suffice for the slope
trichotomy. For the scalar tests only those coefficients, the sum
factorization and the original equation modulo q² are needed.
-/

@[expose] public section
namespace Proofs.Beal.VariableSlope
open Polynomial

noncomputable section

/-- Cross product of the two congruences for the conjugate quotient. -/
def crossDifference (q : ℕ) (a b : ZMod (q^2)) : (ZMod (q^2))[X] :=
  (C a + C b * X)^q * (C b + C a * X^q) -
  (C b + C a * X)^q * (C a + C b * X^q)

variable {q : ℕ}

private def red (q : ℕ) : ZMod (q^2) →+* ZMod q :=
  ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q)

variable [hq : Fact q.Prime]

private theorem red_zero {x : ZMod (q^2)} :
    (q : ZMod (q^2))*x = 0 ↔ red q x = 0 := by
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
    ZMod.natCast_eq_zero_iff, sq]
  exact mul_dvd_mul_iff_left hq.out.ne_zero

private theorem unit {x : ZMod (q^2)} (h : red q x ≠ 0) : IsUnit x := by
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, ne_eq, ZMod.natCast_eq_zero_iff] at h
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow hq.out (by decide : 0 < 2)).mpr h

/-- Congruence modulo q lifts to congruence of q-th powers modulo q². -/
theorem lift_power {R : Type*} [CommRing R] {x y : R} (h : (q : R) ∣ x-y) :
    (q : R)^2 ∣ x^q-y^q := by
  have hd := hq.out.dvd_add_pow_sub_pow_of_dvd (x-y) y
    (r := (q : R)^2) ((pow_dvd_pow_of_dvd h 2).trans (pow_dvd_pow _ hq.out.two_le))
    (by rw [sq]; exact mul_dvd_mul dvd_rfl h)
  rwa [sub_add_cancel] at hd

private theorem pow_eq {x y : ZMod (q^2)} (h : red q x = red q y) :
    x^q = y^q := by
  have hd : (q : ZMod (q^2)) ∣ x-y := by
    obtain ⟨n,e⟩ := ZMod.natCast_zmod_surjective (x-y)
    have hm : red q (n : ZMod (q^2)) = 0 := by rw [e,map_sub,h,sub_self]
    rw [map_natCast,ZMod.natCast_eq_zero_iff] at hm
    rw [← e]
    exact Nat.cast_dvd_cast hm
  have hi := lift_power hd
  rwa [← Nat.cast_pow,ZMod.natCast_self,zero_dvd_iff,sub_eq_zero] at hi

private theorem qth {x : ZMod (q^2)} (h : red q x ≠ 0) : (x^q)^(q-1) = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact (pow_eq (x:=x^(q-1)) (y:=1)
    (by rw [map_pow,map_one,ZMod.pow_card_sub_one_eq_one h])).trans (one_pow q)

/-- The projective slope is an axis or one of the two diagonals.
One only needs the constant and linear coefficients. -/
theorem slope_of_coefficients {x y : ZMod (q^2)} (ho : Odd q)
    (hp : (q : ZMod (q^2))*x ≠ 0 ∨ (q : ZMod (q^2))*y ≠ 0)
    (constant : x^q*y = y^q*x)
    (linear : (q : ZMod (q^2))*x^(q-1)*y*y = (q : ZMod (q^2))*y^(q-1)*x*x) :
    x = 0 ∨ y = 0 ∨ x = y ∨ x+y = 0 := by
  simp only [ne_eq,red_zero] at hp
  by_cases hx : red q x = 0
  · have hy := hp.resolve_left (not_not.mpr hx)
    left
    apply ((unit hy).pow q).mul_left_cancel
    rw [← constant, pow_eq (hx.trans (map_zero _).symm),
      zero_pow hq.out.ne_zero,zero_mul,mul_zero]
  by_cases hy : red q y = 0
  · right; left
    apply ((unit hx).pow q).mul_left_cancel
    rw [constant, pow_eq (hy.trans (map_zero _).symm),
      zero_pow hq.out.ne_zero,zero_mul,mul_zero]
  have hl : red q (x^(q-1)*y*y) = red q (y^(q-1)*x*x) := by
    rw [← sub_eq_zero, ← map_sub, ← red_zero,mul_sub,sub_eq_zero]
    simpa only [mul_assoc] using linear
  rw [map_mul,map_mul,map_pow,map_mul,map_mul,map_pow,
    ZMod.pow_card_sub_one_eq_one hx,ZMod.pow_card_sub_one_eq_one hy,
    one_mul,one_mul,← sq,← sq] at hl
  right; right
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hl with h | h
  · left
    apply ((unit hx).pow q).mul_left_cancel
    exact ((congrArg (· * x) (pow_eq h).symm).trans constant.symm)
  · right
    rw [← neg_eq_iff_add_eq_zero]
    have he := pow_eq (h.trans (map_neg _ _).symm)
    rw [ho.neg_pow] at he
    apply ((unit hx).pow q).mul_left_cancel
    rw [mul_neg,constant,he,neg_mul]

/-- The full cross-product condition implies the same trichotomy. -/
theorem slope {x y : ZMod (q^2)} (ho : Odd q)
    (hp : (q : ZMod (q^2))*x ≠ 0 ∨ (q : ZMod (q^2))*y ≠ 0)
    (hf : crossDifference q x y = 0) :
    x = 0 ∨ y = 0 ∨ x = y ∨ x+y = 0 := by
  have constant := congrArg (eval 0) hf
  have linear := congrArg (fun f => eval 0 (derivative f)) hf
  have hs : q - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hq.out.one_lt
  simp [crossDifference, sub_eq_zero, zero_pow hq.out.ne_zero] at constant
  simp [crossDifference, derivative_mul, derivative_pow, sub_eq_zero,
    zero_pow hq.out.ne_zero, zero_pow hs] at linear
  exact slope_of_coefficients ho hp constant linear

/-- The powers which would have to be trivial on the three excluded branches.
All conditions involve ordinary rational integers modulo q². -/
structure ScalarTests (p q : ℕ) : Prop where
  away : ¬ q ∣ p
  axis : (p : ZMod (q^2))^(q-1) ≠ 1
  diagonal : ((2 : ZMod (q^2))^(p-1))^(q-1) ≠ 1
  ramified : ((2 : ZMod (q^2))^(p-1) * (p : ZMod (q^2))^p)^(q-1) ≠ 1

variable {p : ℕ}

/-- Raising a nontrivial Fermat quotient to a power prime to q
keeps it nontrivial. -/
private theorem preserve {x : ZMod (q^2)} {m : ℕ} (hx : red q x ≠ 0)
    (ht : x^(q-1) ≠ 1) (hm : ¬ q ∣ m) : (x^m)^(q-1) ≠ 1 := by
  intro h
  have hqpow : (x^(q-1))^q = 1 := by rw [← pow_mul, Nat.mul_comm,pow_mul,qth hx]
  rw [← pow_mul,Nat.mul_comm,pow_mul] at h
  exact hm (orderOf_eq_prime hqpow ht ▸ orderOf_dvd_of_pow_eq_one h)

private theorem two_red (hl : 2 < q) : red q (2 : ZMod (q^2)) ≠ 0 := by
  rw [map_ofNat, ← Nat.cast_two, ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) hl

/-- The simpler three standard non-Wieferich tests imply the direct tests. -/
theorem ScalarTests.of_nonwieferich (hl : 2 < q) (hp : ¬ q ∣ p) (hm : ¬ q ∣ p-1)
    (ht : (2 : ZMod (q^2))^(q-1) ≠ 1) (htp : (p : ZMod (q^2))^(q-1) ≠ 1)
    (htr : ((2 : ZMod (q^2))^(p-1) * (p : ZMod (q^2))^p)^(q-1) ≠ 1) :
    ScalarTests p q :=
  ⟨hp, htp, preserve (two_red hl) ht hm, htr⟩

private theorem qth_of_unit {a x : ZMod (q^2)} (hx : red q x ≠ 0) (h : x = a^q) :
    x^(q-1) = 1 := by
  subst x
  rw [map_pow] at hx
  exact qth (fun h => hx (by rw [h,zero_pow hq.out.ne_zero]))

/-- Comparing the two q-th powers cancels the common unit. -/
private theorem quotient {c x y z : ZMod (q^2)} (hn : red q x ≠ 0)
    (hc : red q c ≠ 0) (hx : x = y^q) (hcx : c*x = z^q) : c^(q-1) = 1 := by
  have h : red q (c*x) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hc hn
  have hh := qth_of_unit h hcx
  rwa [mul_pow,qth_of_unit hn hx,mul_one] at hh

/-- The factorization of the sum gives a second q-th power after
multiplication by p^e. -/
private theorem sum_power {x v : ZMod (q^2)} {e : ℕ}
    (hs : x = (p : ZMod (q^2))^((q-1)*e)*v^q) :
    (p : ZMod (q^2))^e*x = ((p : ZMod (q^2))^e*v)^q := by
  rw [hs,← mul_assoc,← pow_add,mul_pow,← pow_mul, Nat.mul_comm e q,
    show e + (q-1)*e = q*e by
      conv_rhs => rw [← Nat.sub_add_cancel hq.out.one_le,Nat.add_mul,one_mul]
      exact Nat.add_comm _ _]

private theorem away {x v : ZMod (q^2)} {e : ℕ}
    (hp : red q (p : ZMod (q^2)) ≠ 0)
    (hs : x = (p : ZMod (q^2))^((q-1)*e)*v^q) :
    red q x = 0 ↔ red q v = 0 := by
  rw [hs,map_mul,map_pow,map_pow,mul_eq_zero,
    or_iff_right (pow_ne_zero _ hp), pow_eq_zero_iff hq.out.ne_zero]

private theorem p_red (ht : ScalarTests p q) : red q (p : ZMod (q^2)) ≠ 0 := by
  rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
  exact ht.away

private theorem axis {x z v : ZMod (q^2)} (ht : ScalarTests p q)
    (hx : red q x ≠ 0) (hc : x^p = z^q)
    (hs : x = (p : ZMod (q^2))^(q-1)*v^q) : False := by
  have h : (p : ZMod (q^2))*x = ((p : ZMod (q^2))*v)^q := by
    simpa using sum_power (p:=p) (e:=1) (by simpa using hs)
  apply preserve (p_red ht) ht.axis ht.away
  exact quotient (by rw [map_pow]; exact pow_ne_zero _ hx)
    (by rw [map_pow]; exact pow_ne_zero _ (p_red ht)) hc
    (z:=((p : ZMod (q^2))*v)^p) (by rw [← mul_pow,h,← pow_mul,Nat.mul_comm,pow_mul])

private theorem diagonal {x z v : ZMod (q^2)} {e : ℕ}
    (hl : 2 < q) (ht : ScalarTests p q) (he : e = 0 ∨ e = 1)
    (hx : red q x ≠ 0) (hc : x^p+x^p = z^q)
    (hs : x+x = (p : ZMod (q^2))^((q-1)*e)*v^q) : False := by
  have hp : p ≠ 0 := fun h => ht.away (h ▸ dvd_zero _)
  have h := sum_power hs
  let t := (2 : ZMod (q^2))^(p-1)*((p : ZMod (q^2))^e)^p
  have hn : red q (x^p+x^p) ≠ 0 := by
    rw [← two_mul,map_mul,map_pow]
    exact mul_ne_zero (two_red hl) (pow_ne_zero p hx)
  have ht' : red q t ≠ 0 := by
    unfold t
    rw [map_mul, map_pow, map_pow,map_pow]
    exact mul_ne_zero (pow_ne_zero _ (two_red hl)) (pow_ne_zero _ (pow_ne_zero _ (p_red ht)))
  have r : t * (x^p+x^p) = (((p : ZMod (q^2))^e*v)^p)^q := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,← h,← two_mul,← two_mul,mul_pow,mul_pow]
    rw [show (2 : ZMod (q^2))^p = 2^(p-1)*2 by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp)]]
    unfold t
    ring
  have bad := quotient hn ht' hc r
  rcases he with rfl | rfl
  · exact ht.diagonal (by simpa [t] using bad)
  · exact ht.ramified (by simpa [t] using bad)

/-- The two surviving branches in the residue ring. -/
theorem residue_branches {x y z v : ZMod (q^2)} {e : ℕ}
    (hl : 2 < q) (ht : ScalarTests p q)
    (hp : (q : ZMod (q^2))*x ≠ 0 ∨ (q : ZMod (q^2))*y ≠ 0)
    (he : e = 0 ∨ e = 1) (heq : x^p + y^p = z^q)
    (hs : x+y = (p : ZMod (q^2))^((q-1)*e)*v^q)
    (hf : crossDifference q x y = 0) :
    (e = 0 ∧ x*y = 0 ∧ (q : ZMod (q^2))*v ≠ 0) ∨
    (x+y = 0 ∧ (q : ZMod (q^2))*v = 0 ∧ (q : ZMod (q^2))*(x*y) ≠ 0) := by
  have hpn : p ≠ 0 := fun h => ht.away (h ▸ dvd_zero _)
  have h := slope (hq.out.odd_of_ne_two hl.ne') hp hf
  have hv := away (p_red ht) hs
  simp only [ne_eq,red_zero] at hp ⊢
  rcases h with rfl | rfl | rfl | hneg
  · simp only [map_zero, not_true_eq_false, false_or, zero_add,
      zero_pow hpn] at hp hv heq hs
    refine Or.inl ⟨he.resolve_right ?_,zero_mul _,mt hv.mpr hp⟩
    rintro rfl
    exact axis ht hp heq (by simpa using hs)
  · simp only [map_zero, not_true_eq_false, or_false, add_zero,
      zero_pow hpn] at hp hv heq hs
    refine Or.inl ⟨he.resolve_right ?_,mul_zero _,mt hv.mpr hp⟩
    rintro rfl
    exact axis ht hp heq (by simpa using hs)
  · exact (diagonal hl ht he (or_self_iff.mp hp) heq hs).elim
  · refine Or.inr ⟨hneg,hv.mp (by rw [hneg,map_zero]),?_⟩
    rw [eq_neg_of_add_eq_zero_right hneg] at hp ⊢
    have hx : red q x ≠ 0 := by simpa using hp
    rw [map_mul,map_neg]
    exact mul_ne_zero hx (neg_ne_zero.mpr hx)

/-- For every p satisfying the explicit scalar tests, the positive diagonal
and the ramified axes are impossible. Neither primality of p nor a relative
size bound on the two exponents enters this implication. -/
theorem integer_branches {a b c u : ℤ} {e : ℕ}
    (hl : 2 < q) (ht : ScalarTests p q)
    (hab : IsCoprime a b) (he : e = 0 ∨ e = 1)
    (heq : a^p + b^p = c^q) (hs : a+b = (p : ℤ)^((q-1)*e)*u^q)
    (hf : crossDifference q (a : ZMod (q^2)) b = 0) :
    (e = 0 ∧ (q : ℤ)^2 ∣ a*b ∧ ¬ (q : ℤ) ∣ u) ∨
    ((q : ℤ)^2 ∣ a+b ∧ (q : ℤ) ∣ u ∧ ¬ (q : ℤ) ∣ a*b) := by
  have hp : (q : ZMod (q^2))*(a : ZMod (q^2)) ≠ 0 ∨ (q : ZMod (q^2))*(b : ZMod (q^2)) ≠ 0 := by
    have h : IsCoprime (a : ZMod q) (b : ZMod q) := hab.intCast
    simpa only [ne_eq, red_zero, map_intCast] using h.ne_zero_or_ne_zero
  have eq := congrArg (fun t : ℤ => (t : ZMod (q^2))) heq
  have sum := congrArg (fun t : ℤ => (t : ZMod (q^2))) hs
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at eq sum
  have h := residue_branches hl ht hp he eq sum hf
  rw [← Int.cast_mul, ← Int.cast_add] at h
  simpa only [ne_eq, red_zero, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_pow] using h

#print axioms lift_power
#print axioms slope_of_coefficients
#print axioms slope
#print axioms ScalarTests.of_nonwieferich
#print axioms integer_branches

end
end Proofs.Beal.VariableSlope
