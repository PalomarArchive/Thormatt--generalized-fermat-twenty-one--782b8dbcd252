module

public import Proofs.Beal.VariableConductorMatrix
import Mathlib.Tactic

/-! # The conductor line when q divides p−1 exactly once

Write p=1+q t. Then multiplying a rational q-unit r by p^(2k) adds
2ktr to its first correction digit. This reaches r^q for one k modulo q.
The conductor identity expresses the same multiplier as a unit times
a q-th power, allowing detection of an actual local power.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorLine
open NumberField VariableRealFactor VariableConductorMatrix
noncomputable section
set_option maxHeartbeats 900000

private theorem first_order (q t : ℤ) (n : ℕ) :
    q^2 ∣ (1+q*t)^n - (1+q*n*t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨(1+q*t)*x+n*t^2,?_⟩
    rw [pow_succ,Nat.cast_succ]
    linear_combination (1+q*t)*hx

variable {p q : ℕ} [hq : Fact q.Prime]

/-- Clear the rational residue by a bounded, even power of the conductor.
The target can always be taken to be the q-th power of r itself. -/
theorem scalar (hl : 2 < q) (hd : q ∣ p-1) (hnd : ¬ q^2 ∣ p-1)
    (r : ℤ) (hr : ¬ (q:ℤ) ∣ r) :
    ∃ k < q, (q:ℤ)^2 ∣ (p:ℤ)^(2*k)*r-r^q := by
  obtain ⟨t,ht⟩ := hd
  have nt : (t:ZMod q) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    intro h
    apply hnd
    rw [ht,sq]
    exact mul_dvd_mul_left _ h
  have nr : (r:ZMod q) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd r q).mp hr
  have n2 : (2:ZMod q) ≠ 0 := by
    rw [←Nat.cast_two,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hl
  have hp : (p:ℤ) = 1+(q:ℤ)*t := by
    have pos : 0 < p := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at hnd
      exact hnd (dvd_zero _)
    exact_mod_cast (show p = 1+q*t by omega)
  have hdigit : (q:ℤ) ∣ r^q-r := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,ZMod.pow_card,sub_self]
  obtain ⟨d,hd⟩ := hdigit
  let k := ((d:ZMod q)/(2*t*r)).val
  have hlin : (q:ℤ) ∣ ((2*k:ℕ):ℤ)*t*r-d := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_mul,
      Int.cast_natCast,Int.cast_natCast,Nat.cast_mul,Nat.cast_two,sub_eq_zero]
    dsimp only [k]
    rw [ZMod.natCast_zmod_val]
    field_simp
  obtain ⟨v,hv⟩ := hlin
  obtain ⟨w,hw⟩ := first_order (q:ℤ) t (2*k)
  refine ⟨k,ZMod.val_lt _,w*r+v,?_⟩
  rw [hp]
  linear_combination r*hw + (q:ℤ)*hv - hd

variable {K : Type*} [Field K]

/-- Detection at residue 1 also detects any rational unit q-th power. -/
theorem at_power (detect : Detection q K) (ε : (O K)ˣ) (w : O K)
    (r : ℤ) (hr : ¬ (q:ℤ) ∣ r)
    (h : (q:O K)^2 ∣ (ε:O K)*w^q-(r:O K)^q) : ∃ v : (O K)ˣ, ε = v^q := by
  obtain ⟨x,y,hxy⟩ := (Nat.prime_iff_prime_int.mp hq.out).coprime_iff_not_dvd.mpr hr
  have hd : (q:ℤ) ∣ r*y-1 := ⟨-x,by linear_combination hxy⟩
  have hd' : (q:O K) ∣ (r:O K)*(y:O K)-1 := by
    simpa using map_dvd (Int.castRingHom (O K)) hd
  have hpow := VariableSlope.lift_power hd'
  rw [one_pow,mul_pow] at hpow
  apply detect ε (w*y)
  convert dvd_add (dvd_mul_of_dvd_left h ((y:O K)^q)) hpow using 1
  rw [mul_pow]
  ring

variable [NumberField K] [IsCMField K] [hp : Fact p.Prime]
variable {z : K} (hz : IsPrimitiveRoot z p)

/-- The real unit κ with δ^(p−1) κ = p². -/
def conductor : (O K)ˣ := (ramification_scale hz).choose

theorem conductor_spec : (delta hz)^(p-1) * (conductor hz:O K) = (p:O K)^2 :=
  (ramification_scale hz).choose_spec

omit hq in
private theorem scaled (ε : (O K)ˣ) (w : O K) {m : ℕ} (hm : p-1 = q*m) (k : ℕ) :
    (p:O K)^(2*k)*((ε:O K)*w^q) =
      ((ε*conductor hz^k : (O K)ˣ):O K) * ((delta hz)^(m*k)*w)^q := by
  rw [pow_mul,←conductor_spec hz,mul_pow,Units.val_mul,Units.val_pow_eq_pow_val,
    mul_pow ((delta hz)^(m*k)),←pow_mul,←pow_mul,hm,show q*m*k=m*k*q by ring]
  ring

/-- All classes with a rational residue lie on the conductor line.
The exponent may be chosen separately, for example by a finite test. -/
theorem clear_unit (hd : q ∣ p-1) (detect : Detection q K)
    (ε : (O K)ˣ) (w : O K) (r : ℤ) (hr : ¬ (q:ℤ) ∣ r)
    (h : (q:O K)^2 ∣ (ε:O K)*w^q - (r:O K))
    {k : ℕ} (hk : (q:ℤ)^2 ∣ (p:ℤ)^(2*k)*r-r^q) :
    ∃ v : (O K)ˣ, ε*conductor hz^k = v^q := by
  obtain ⟨m,hm⟩ := hd
  have hc : (q:O K)^2 ∣ (p:O K)^(2*k)*(r:O K)-(r:O K)^q := by
    simpa using map_dvd (Int.castRingHom (O K)) hk
  apply at_power detect _ ((delta hz)^(m*k)*w) r hr
  rw [←scaled hz ε w hm k]
  convert dvd_add (dvd_mul_of_dvd_right h ((p:O K)^(2*k))) hc using 1
  ring

include hz in
/-- Clear with a prescribed exponent. -/
theorem clear_at (hd : q ∣ p-1) (detect : Detection q K)
    (ε : (O K)ˣ) (w : O K) (r : ℤ) (hr : ¬ (q:ℤ) ∣ r)
    (h : (q:O K)^2 ∣ (ε:O K)*w^q - (r:O K))
    {k : ℕ} (hk : (q:ℤ)^2 ∣ (p:ℤ)^(2*k)*r-r^q) :
    ∃ y : O K, (p:O K)^(2*k)*((ε:O K)*w^q) = y^q := by
  obtain ⟨v,hv⟩ := clear_unit hz hd detect ε w r hr h hk
  obtain ⟨m,hm⟩ := hd
  refine ⟨(v:O K)*((delta hz)^(m*k)*w),?_⟩
  rw [scaled hz ε w hm k,hv,Units.val_pow_eq_pow_val,mul_pow (v:O K)]

include hz in
/-- Bounded conductor correction and the resulting global q-th power. -/
theorem clear (hl : 2 < q) (hd : q ∣ p-1) (hnd : ¬ q^2 ∣ p-1) (detect : Detection q K)
    (ε : (O K)ˣ) (w : O K) (r : ℤ) (hr : ¬ (q:ℤ) ∣ r)
    (h : (q:O K)^2 ∣ (ε:O K)*w^q - (r:O K)) :
    ∃ k < q, (q:ℤ)^2 ∣ (p:ℤ)^(2*k)*r-r^q ∧
      ∃ y : O K, (p:O K)^(2*k)*((ε:O K)*w^q) = y^q := by
  obtain ⟨k,lt,hk⟩ := scalar hl hd hnd r hr
  exact ⟨k,lt,hk,clear_at hz hd detect ε w r hr h hk⟩

#print axioms scalar
#print axioms at_power
#print axioms conductor_spec
#print axioms clear_unit
#print axioms clear_at
#print axioms clear

end
end Proofs.Beal.VariableConductorLine
