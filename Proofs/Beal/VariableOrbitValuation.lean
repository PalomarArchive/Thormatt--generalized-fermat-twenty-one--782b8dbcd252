module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-! # Exact primary order from a corrected class number identity -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitValuation
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

/-- The correction factor and the orbit index have trivial q-part.
All q-divisibility, including repeated factors, is read from the
remaining numerator. The correction may be divisible by other primes. -/
theorem transfer {q a b h u : ℕ} (hq : q.Prime) (ha : ¬q∣a) (hu : ¬q∣u)
    (eq : a*h=b*u) (n : ℕ) : q^n ∣ h ↔ q^n ∣ b := by
  constructor
  · intro hd
    apply ((hq.coprime_iff_not_dvd.mpr hu).pow_left n).dvd_of_dvd_mul_right
    rw [←eq]
    exact dvd_mul_of_dvd_right hd _
  · intro hd
    apply ((hq.coprime_iff_not_dvd.mpr ha).pow_left n).dvd_of_dvd_mul_left
    rw [eq]
    exact dvd_mul_of_dvd_left hd _

/-- The two integer products may share arbitrary known factors of q. -/
theorem exact_part {q a b h u i j : ℕ} (hq : q.Prime) (ha : ¬q∣a)
    (hb : ¬q∣b) (hu : ¬q∣u)
    (eq : q^i*a*h=q^(i+j)*b*u) : q^j∣h ∧ ¬q^(j+1)∣h := by
  rw [pow_add,mul_assoc,mul_assoc,mul_assoc] at eq
  have e : a*h=(q^j*b)*u := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos i)
    simpa only [mul_assoc] using eq
  rw [transfer hq ha hu e,transfer hq ha hu e,pow_succ]
  exact ⟨dvd_mul_right ..,fun hd =>
    hb ((Nat.mul_dvd_mul_iff_left (pow_pos hq.pos j)).mp hd)⟩

#print axioms transfer
#print axioms exact_part

end
end Proofs.Beal.VariableOrbitValuation
