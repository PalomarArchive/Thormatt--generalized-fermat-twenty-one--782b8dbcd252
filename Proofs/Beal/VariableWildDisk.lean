module

public import Proofs.Beal.Variable755Delta
public import Proofs.Beal.VariableConductorRoots
import Mathlib.Tactic

/-! # Recovering the local exponent when q divides p−1

A scalar congruence up to δˡ is reduced to a scalar congruence by
multiplying by a q-th power. The residual exponent is e + (q−1)l.
Its vanishing in the folded equation forces e = l on the two possible
ramification exponents. The remaining word may lie in a nontrivial kernel.
-/

@[expose] public section
namespace Proofs.Beal.VariableWildDisk
open NumberField VariableUnits VariableRealFactor
open VariableMatrix (DigitData entry index)
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8000

/-- The linear system including the additional column for δ. -/
structure Control (p q : ℕ) [Fact p.Prime] [Fact q.Prime] where
  dvd : q ∣ p-1
  large : 2 < q
  data : DigitData p q
  allowed : Word p q → Prop
  folded : ∀ (f : Word p q) (r : ZMod q),
    (∀ i, ∑ j, entry q data.d data.inv i j * f j = r * ((data.d (index i):ZMod q) - data.d 1)) →
    r = 0 ∧ allowed f

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
  [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)

def Basis (q : ℕ) [Fact q.Prime] : Prop :=
  ∀ ε : (O K)ˣ, ∃ (f : Word p q) (v : (O K)ˣ), ε = unitWord hz f * v^q

variable (C : Control p q)

include C in
theorem Control.smaller : q < p := VariableConductorRoots.smaller C.dvd
include C in
theorem Control.coprime : q.Coprime p := (Nat.coprime_primes hq.out hp.out).mpr C.smaller.ne
include C in
theorem Control.odd : Odd p := hp.out.odd_of_ne_two (C.large.trans C.smaller).ne'

omit hq [IsCyclotomicExtension {p} ℚ K] in
private theorem invert (coprime : q.Coprime p) (l : ℕ) :
    ∃ v : O K, (q:O K)^2 ∣ delta hz ^ l * v - 1 := by
  have cop : IsCoprime (q:O K) (p:O K) := by
    simpa using coprime.isCoprime.intCast (R := O K)
  have co : IsCoprime ((q:O K)^2) (delta hz) := cop.pow.of_isCoprime_of_dvd_right (delta_dvd hz)
  obtain ⟨a,b,h⟩ := co.pow_right (n:=l)
  exact ⟨b,-a,by linear_combination h⟩

theorem local_word (f : Word p q) (e l : ℕ) (he : e=0 ∨ e=1) (hl : l=0 ∨ l=1)
    (w : O K) (r : ℤ) (hr : ¬(q:ℤ) ∣ r)
    (hd : (q:O K)^2 ∣ delta hz^e * ((unitWord hz f:O K)*w^q) - delta hz^l * r) :
    e = l ∧ C.allowed f := by
  obtain ⟨v,hv⟩ := invert hz C.coprime l
  have clear : (q:O K)^2 ∣ delta hz^(e+(q-1)*l) * ((unitWord hz f:O K)*(w*v)^q) - r := by
    have dh := hv.trans (sub_dvd_pow_sub_pow _ _ q)
    rw [one_pow,mul_pow,show (delta hz^l)^q = (delta hz^l)^(q-1)*delta hz^l by
      rw [←pow_succ,Nat.sub_add_cancel hq.out.one_le]] at dh
    have tot := dvd_add (dvd_mul_of_dvd_left hd ((delta hz^l)^(q-1) * v^q))
      (dvd_mul_of_dvd_left dh (r:O K))
    convert tot using 1
    rw [pow_add,mul_comm (q-1) l,pow_mul,mul_pow]
    ring
  have eq := Variable755Delta.folded hz C.smaller C.large C.data f (e+(q-1)*l) (w*v) r hr clear
  obtain ⟨rel,word⟩ := C.folded f _ eq
  refine ⟨?_,word⟩
  have dv := (ZMod.natCast_eq_zero_iff _ _).mp (neg_eq_zero.mp rel)
  have lt := C.large
  rcases he with rfl | rfl <;> rcases hl with rfl | rfl
  · rfl
  · simp only [mul_one,zero_add] at dv
    have := Nat.le_of_dvd (by omega : 0 < q-1) dv
    omega
  · simp only [mul_zero,add_zero] at dv
    have := Nat.le_of_dvd Nat.one_pos dv
    omega
  · rfl

theorem recognize (basis : Basis hz q) (e l : ℕ) (he : e=0 ∨ e=1) (hl : l=0 ∨ l=1)
    (ε : (O K)ˣ) (w : O K) (r : ℤ) (hr : ¬(q:ℤ) ∣ r)
    (hd : (q:O K)^2 ∣ delta hz^e * ((ε:O K)*w^q) - delta hz^l * r) :
    e = l ∧ ∃ f : Word p q, C.allowed f ∧ ∃ y : O K, (ε:O K)*w^q = (unitWord hz f:O K)*y^q := by
  obtain ⟨f,v,rfl⟩ := basis ε
  rw [Units.val_mul,Units.val_pow_eq_pow_val,mul_assoc,←mul_pow] at hd ⊢
  obtain ⟨eq,h⟩ := local_word hz C f e l he hl _ r hr hd
  exact ⟨eq,f,h,_,rfl⟩

#print axioms local_word
#print axioms recognize
end
end Proofs.Beal.VariableWildDisk
