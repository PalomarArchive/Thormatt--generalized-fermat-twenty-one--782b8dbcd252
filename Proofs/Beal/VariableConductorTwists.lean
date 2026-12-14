module

public import Proofs.Beal.VariableCharacter
import Mathlib.Tactic

/-! # Uniform checks for rational twists of the infinity disk

At p = 1 + q m the extra factor p^k preserves the residue b of the
first lift and adds k m to the shift. Eliminate this scalar by subtracting
the Frobenius conjugate of a quadratic. A nonzero eliminant suffices for
all k. A nonzero trace of b excludes every shift in its field.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorTwists
open Finset VariableCharacter
noncomputable section

variable {q : ℕ} {L : Type*} [Field L]

section Digits
variable {R : Type*} [CommRing R] [CharP L q] (f : R →+* L)

private theorem principal (m : R) (k : ℕ) :
    ∃ t : R, (1 + q*m)^k = 1 + q*t ∧ f t = k * f m := by
  induction k with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht, ft⟩ := ih
    refine ⟨t+m+q*t*m, ?_, ?_⟩
    · rw [pow_succ, ht]
      ring
    · simp only [map_add, map_mul, map_natCast, CharP.cast_eq_zero L q, ft, Nat.cast_succ]
      ring

variable [IsDomain R] [CharZero R] [hq : Fact q.Prime]

/-- Transport an exact first digit under a simultaneous twist of the
two lifts. The codomain need only have characteristic q. -/
theorem twisted_digit {p m k : ℕ} (hp : p = 1 + q*m) {β γ E E' : R}
    (ne : γ ≠ 0) (base : β = γ^q * (1 + q*E))
    (twisted : (p:R)^k * β = ((p:R)^k * γ)^q * (1 + q*E')) :
    f ((p:R)^k * γ) = f γ ∧ f E' = f E + k*m := by
  have h : (p:R) = 1 + q*(m:R) := by rw [hp,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  obtain ⟨t,ht,ft⟩ := principal (q:=q) f (m:R) k
  obtain ⟨u,hu,fu⟩ := principal (q:=q) f t q
  rw [map_natCast] at ft
  rw [CharP.cast_eq_zero L q,zero_mul] at fu
  rw [h,ht] at twisted ⊢
  refine ⟨by simp, ?_⟩
  rw [base,mul_left_comm,mul_pow,hu,mul_comm (1 + (q:R)*u),mul_assoc] at twisted
  have eq := mul_left_cancel₀ (pow_ne_zero q ne) twisted
  have cancel : t + E + q*t*E = u + E' + q*u*E' := by
    apply mul_left_cancel₀ (show (q:R) ≠ 0 from Nat.cast_ne_zero.mpr hq.out.ne_zero)
    linear_combination eq
  have image := congrArg f cancel
  simp only [map_add,map_mul,map_natCast,CharP.cast_eq_zero L q,ft,fu,zero_mul,
    zero_add,add_zero] at image
  rw [← image,add_comm]

end Digits

/-- The exact infinity resultant. In general b is outside the prime field. -/
theorem infinity (s b : L) :
    resultant q s b b = b^q * (s+1)^q - b * s^(q-1) := by
  rw [resultant,show s*b+b=b*(s+1) by ring,mul_pow]

/-- Division-free linear coefficient of the quadratic in the twist. -/
def linear (q : ℕ) (s b : L) : L := b^q * (s+s^q+1) - b

/-- Constant coefficient after multiplying the resultant by the shift. -/
def constant (q : ℕ) (s b : L) : L := b^q * s * (s^q+1) - b * s^q

def quadratic (q : ℕ) (s b c : L) : L :=
  b^q * c^2 + linear q s b * c + constant q s b

/-- Clear denominators before eliminating the unknown prime-field scalar. -/
def eliminant (q : ℕ) (s b : L) : L :=
  let C := b^q
  let A := linear q s b
  let B := constant q s b
  let D := A*C^q - A^q*C
  let N := B^q*C - B*C^q
  C*N^2 + A*N*D + B*D^2

variable [hq : Fact q.Prime] [CharP L q]

theorem equation {c : L} (hc : c^q = c) (s b : L) :
    (s+c)*resultant q (s+c) b b = quadratic q s b c := by
  rw [infinity,mul_sub,mul_left_comm (s+c) b,← pow_succ',Nat.sub_add_cancel hq.out.one_le,
    add_pow_char,add_pow_char,one_pow,hc,quadratic,linear,constant]
  ring

/-- At most two rational shifts can fail at the same nonzero residue. -/
theorem at_most_two {s b x y z : L} (hb : b ≠ 0)
    (hx : x^q=x) (hy : y^q=y) (hz : z^q=z)
    (rx : resultant q (s+x) b b = 0) (ry : resultant q (s+y) b b = 0)
    (rz : resultant q (s+z) b b = 0) (xy : x ≠ y) (xz : x ≠ z) : y = z := by
  have root {c : L} (hc : c^q=c) (hr : resultant q (s+c) b b=0) :
      quadratic q s b c = 0 := by rw [← equation hc,hr,mul_zero]
  have eq : b^q * (x-y) * (x-z) * (y-z) = 0 := by
    have h₁ := root hx rx
    have h₂ := root hy ry
    have h₃ := root hz rz
    unfold quadratic at h₁ h₂ h₃
    linear_combination (y-z)*h₁ - (x-z)*h₂ + (x-y)*h₃
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left
    (mul_ne_zero (mul_ne_zero (pow_ne_zero q hb) (sub_ne_zero.mpr xy)) (sub_ne_zero.mpr xz)))

/-- A nonzero eliminant simultaneously rules out zero shifts and
zero resultants for all twists in the prime field. -/
theorem all_tests {s b : L} (good : eliminant q s b ≠ 0) {c : L} (hc : c^q=c) :
    s+c ≠ 0 ∧ resultant q (s+c) b b ≠ 0 := by
  apply (mul_ne_zero_iff).mp
  intro bad
  let C := b^q
  let A := linear q s b
  let B := constant q s b
  let D := A*C^q - A^q*C
  let N := B^q*C - B*C^q
  have eq : C*c^2 + A*c + B = 0 := by
    change quadratic q s b c = 0
    rw [← equation hc,bad]
  have fq := congrArg (frobenius L q) eq
  simp only [map_add,map_mul,map_pow,map_zero,frobenius_def,hc] at fq
  have dc : D*c = N := by
    unfold D N
    linear_combination C^q*eq - C*fq
  apply good
  change C*N^2 + A*N*D + B*D^2 = 0
  rw [← dc]
  linear_combination D^2*eq

theorem all_resultants {s b : L} (good : eliminant q s b ≠ 0) {c : L} (hc : c^q=c) :
    resultant q (s+c) b b ≠ 0 := (all_tests good hc).2

theorem all_shifts {s : L} (good : s^q ≠ s) {c : L} (hc : c^q = c) : s+c ≠ 0 := by
  intro h
  have eq := congrArg (frobenius L q) h
  rw [map_add,map_zero,frobenius_def,frobenius_def,hc] at eq
  exact good (add_right_cancel (eq.trans h.symm))

/-- Combine the first-digit transport with a uniform nonvanishing certificate. -/
theorem twisted_test {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (f : R →+* L)
    {p m k : ℕ} (hp : p = 1 + q*m) {β γ E E' : R} (ne : γ ≠ 0)
    (base : β = γ^q * (1 + q*E))
    (twisted : (p:R)^k * β = ((p:R)^k * γ)^q * (1 + q*E'))
    (good : eliminant q (shift q (f E)) (f γ) ≠ 0) :
    shift q (f E') ≠ 0 ∧
    resultant q (shift q (f E')) (f ((p:R)^k * γ)) (f ((p:R)^k * γ)) ≠ 0 := by
  obtain ⟨hg,he⟩ := twisted_digit f hp ne base twisted
  have hs : shift q (f E') = shift q (f E) + k*m := by rw [he,shift,shift]; ring
  have hc : ((k:L)*m)^q = (k:L)*m := by
    change frobenius L q _ = _
    rw [map_mul,map_natCast,map_natCast]
  rw [hg,hs]
  exact all_tests good hc

omit [CharP L q] in
/-- Vanishing at infinity forces a solution of the Artin–Schreier
equation in the field generated by b and s. -/
theorem artin_schreier {s b : L} (bad : resultant q s b b = 0) :
    let g := (s*b+b)/s
    g - g^q = b := by
  by_cases hs : s = 0
  · rw [hs,resultant,zero_mul,zero_add,zero_pow (by have := hq.out.two_le; omega),
      mul_zero,sub_zero] at bad
    have hb : b = 0 := by_contra fun ne => pow_ne_zero q ne bad
    simp [hb,zero_pow hq.out.ne_zero]
  have h : ((s*b+b)/s)^q = b/s := by
    rw [div_pow,div_eq_div_iff (pow_ne_zero q hs) hs,sub_eq_zero.mp bad,
      mul_assoc,←pow_succ,Nat.sub_add_cancel hq.out.one_le]
  dsimp only
  rw [h,←sub_div,add_sub_cancel_right,mul_div_cancel_left₀ _ hs]

private theorem telescoping {g b : L} (eq : g - g^q = b) (n : ℕ) :
    ∑ i ∈ range n, b^(q^i) = g - g^(q^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : b^(q^n) = g^(q^n) - g^(q^(n+1)) := by
      rw [←eq,sub_pow_char_pow,pow_succ',pow_mul]
    rw [sum_range_succ,ih,step]
    ring

/-- When the trace does not vanish, every shift in the same finite
field works. Explicit fixed-power hypotheses avoid a choice of ambient field. -/
theorem trace_test {s b : L} {n : ℕ} (hb : b^(q^n) = b) (hs : s^(q^n) = s)
    (trace : ∑ i ∈ range n, b^(q^i) ≠ 0) : resultant q s b b ≠ 0 := by
  intro bad
  apply trace
  rw [telescoping (artin_schreier bad),div_pow,add_pow_char_pow,mul_pow,hs,hb,sub_self]

/-- At nonsplit roots the half trace determines the only possible
Artin–Schreier solution with negative sign. -/
theorem half_trace {s b : L} {n : ℕ} (hb : b^(q^n) = -b) (hs : s^(q^n) = s)
    (bad : resultant q s b b = 0) :
    ∑ i ∈ range n, b^(q^i) = 2 * ((s*b+b)/s) := by
  rw [telescoping (artin_schreier bad),div_pow,add_pow_char_pow,mul_pow,hs,hb]
  ring

omit hq [CharP L q] in
private theorem fixed_power {c : L} (hc : c^q=c) (n : ℕ) : c^(q^n)=c := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_mul,ih,hc]

/-- At nonsplit roots at most one twist fails the resultant, even when
the base shift belongs to the prime field. -/
theorem at_most_one {s b x y : L} {n : ℕ} (ht : (2:L) ≠ 0) (ne : b ≠ 0)
    (hb : b^(q^n) = -b) (hs : s^(q^n) = s)
    (hx : x^q=x) (hy : y^q=y)
    (rx : resultant q (s+x) b b = 0) (ry : resultant q (s+y) b b = 0) : x=y := by
  have nonzero {z : L} (bad : resultant q z b b = 0) : z ≠ 0 := by
    intro hz
    rw [hz,infinity,zero_add,one_pow,mul_one,zero_pow (by have := hq.out.two_le; omega),
      mul_zero,sub_zero] at bad
    exact pow_ne_zero _ ne bad
  have eq := mul_left_cancel₀ ht ((half_trace hb
    (by rw [add_pow_char_pow,hs,fixed_power hx]) rx).symm.trans (half_trace hb
    (by rw [add_pow_char_pow,hs,fixed_power hy]) ry))
  rw [div_eq_div_iff (nonzero rx) (nonzero ry)] at eq
  apply mul_left_cancel₀ ne
  linear_combination -eq

#print axioms half_trace
#print axioms at_most_one
#print axioms twisted_test
#print axioms artin_schreier
#print axioms trace_test

#print axioms twisted_digit
#print axioms infinity
#print axioms equation
#print axioms at_most_two
#print axioms all_tests
#print axioms all_resultants
#print axioms all_shifts

end
end Proofs.Beal.VariableConductorTwists
