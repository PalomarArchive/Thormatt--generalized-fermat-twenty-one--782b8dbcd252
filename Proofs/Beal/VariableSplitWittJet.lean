module

public import Proofs.Beal.VariableLocalMatrix
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # Detecting the first power of the variable in the split reduction -/

@[expose] public section
namespace Proofs.Beal.VariableSplitWittJet
open VariableLocalMatrix
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

variable {L : Type*} [Field L] [CharP L 29]
local notation "R" => Truncated 29 L
local notation "t" => T 29 L

def point (a : L) : R := scalar 29 a * (1+t)^25

theorem torsion : (1+t)^29 = 1 := by
  have h : t^28 = 0 := nilpotent 29 L
  rw [add_pow_char,one_pow,show 29 = 28+1 from rfl,pow_succ,h,zero_mul,add_zero]

theorem power (a : L) : point a ^ 29 = (scalar 29 a)^29 := by
  rw [point,mul_pow,pow_right_comm (1+t),torsion,one_pow,mul_one]

theorem seventh (a : L) : point a ^ 7 - (scalar 29 a)^7 = (scalar 29 a)^7 * t := by
  have e : ((1+t)^25)^7 = 1+t := by
    rw [←pow_mul,show 25*7 = 29*6+1 by decide,pow_succ,pow_mul,torsion,one_pow,one_mul]
  rw [point,mul_pow,e,mul_add,mul_one,add_sub_cancel_left]

omit [CharP L 29] in
open PowerSeries in
theorem depth {n : ℕ} (h : t^n = 0) : 28 ≤ n := by
  by_contra! lt
  change reduce 29 L X ^ n = 0 at h
  rw [←map_pow] at h
  have d := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have z := (X_pow_dvd_iff.mp d) n lt
  simp [coeff_X_pow] at z

theorem exact_depth {a : L} (ha : a ≠ 0) {n : ℕ}
    (h : (point a - scalar 29 a)^n = 0) : 28 ≤ n := by
  have d := pow_dvd_pow_of_dvd (sub_dvd_pow_sub_pow (point a) (scalar 29 a) 7) n
  rw [h,zero_dvd_iff,seventh,mul_pow] at d
  exact depth ((((isUnit_iff_ne_zero.mpr ha).map (scalar 29)).pow 7 |>.pow n).mul_right_eq_zero.mp d)

open Polynomial in
theorem unit {a : L} {p : L[X]} (hp : p.eval a ≠ 0) :
    IsUnit (eval₂ (scalar 29) (point a) p) := by
  apply (isUnit_pow_iff (by decide : 29 ≠ 0)).mp
  have e : (point a)^29 = (scalar 29 a)^29 := power a
  change IsUnit (frobenius R 29 (eval₂ (scalar 29) (point a) p))
  rw [hom_eval₂,show frobenius R 29 (point a) = frobenius R 29 (scalar 29 a) from e,
    ←hom_eval₂,eval₂_at_apply]
  exact ((isUnit_iff_ne_zero.mpr hp).map (scalar 29)).map _

#print axioms exact_depth
#print axioms unit

end
end Proofs.Beal.VariableSplitWittJet
