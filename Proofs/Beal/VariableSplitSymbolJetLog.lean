module

public import Proofs.Beal.VariableSplitSymbolJetProject
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-! # Rational logarithmic jets of integral units

The positive coefficients come from the logarithmic derivative. The
constant is specified modulo p² by a Fermat quotient. Allowing all
such constants makes addition of logarithms exact on compatible lifts.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetLog
open VariableSplitSymbolJets VariableSplitSymbolJetBound PowerSeries
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

structure UnitJet (p h N : ℕ) (a : S) : Prop where
  integral : Bound p 0 N 0 a
  ne : constantCoeff a ≠ 0
  inverse : At p 0 (constantCoeff a)⁻¹
  fermat : At p 1 ((constantCoeff a)^h-1)

structure Logs (p h N : ℕ) (a f : S) : Prop extends UnitJet p h N a where
  deriv : a * D f = D a
  base : At p 2 ((constantCoeff a)^h-1 - h*constantCoeff f)

def log (h : ℕ) (a : S) : S :=
  C (((constantCoeff a)^h-1)/h) + integral (a⁻¹ * D a)

variable {p h m N : ℕ} {a b f g : S}

theorem D_integral (f : S) (z : coeff 0 f = 0) : D (integral f) = f := by
  ext n
  rw [coeff_D,integral,coeff_mk]
  by_cases hn : n = 0
  · simp [hn,z]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)

namespace UnitJet
variable (u : UnitJet p h N a)
include u

theorem nz : a ≠ 0 := fun z => u.ne (by rw [z,map_zero])

theorem logs (j : Window p h m N) : Logs p h N a (log h a) := by
  have h₀ : (h:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt j.high))
  refine ⟨u,?_,?_⟩
  · have z : coeff 0 (a⁻¹ * D a) = 0 := by
      rw [coeff_zero_eq_constantCoeff_apply,map_mul,←coeff_zero_eq_constantCoeff_apply (D a),
        coeff_D,Nat.cast_zero,mul_zero,mul_zero]
    rw [log,D_add,D_integral _ z,show D (C _) = 0 by rw [D,derivative_C,mul_zero],zero_add,
      ←mul_assoc,PowerSeries.mul_inv_cancel _ u.ne,one_mul]
  · rw [log,map_add,constantCoeff_C,←coeff_zero_eq_constantCoeff_apply (VariableSplitSymbolJetBound.integral _),VariableSplitSymbolJetBound.integral,
      coeff_mk,Nat.cast_zero,div_zero,add_zero,mul_div_cancel₀ _ h₀,sub_self]
    exact At.zero

variable [Fact p.Prime]

theorem inverse_integral : Bound p 0 N 0 a⁻¹ := by
  apply Bound.of_plain
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    rw [coeff_inv]
    split
    · exact u.inverse
    refine (u.inverse.neg.mul (At.sum _ _ ?_ (r:=0))).mono (by decide)
    rintro ⟨x,y⟩ he
    have ee : x+y=i := Finset.mem_antidiagonal.mp he
    change At p 0 (if y < i then coeff x a * coeff y a⁻¹ else 0)
    split
    · exact ((u.integral.plain x (by omega)).mul (ih y (by omega) (by omega))).mono (by decide)
    · exact At.zero

theorem mul (v : UnitJet p h N b) : UnitJet p h N (a*b) := by
  refine ⟨u.integral.mul v.integral,by rw [map_mul]; exact mul_ne_zero u.ne v.ne,?_,?_⟩
  · rw [map_mul,mul_inv]
    exact u.inverse.mul v.inverse
  · rw [map_mul,mul_pow]
    set x := (constantCoeff a)^h
    set y := (constantCoeff b)^h
    rw [show x*y-1 = (x-1)+(y-1)+(x-1)*(y-1) by ring]
    exact (u.fermat.add v.fermat).add ((u.fermat.mul v.fermat).mono (by decide))

theorem inv : UnitJet p h N a⁻¹ := by
  refine ⟨u.inverse_integral,by rw [constantCoeff_inv]; exact inv_ne_zero u.ne,?_,?_⟩
  · rw [constantCoeff_inv,inv_inv,←coeff_zero_eq_constantCoeff_apply]
    exact u.integral.plain 0 (Nat.zero_le _)
  · rw [constantCoeff_inv,inv_pow]
    have n := pow_ne_zero h u.ne
    have hh : At p 0 (((constantCoeff a)^h)⁻¹) := by
      rw [←inv_pow]
      intro nz
      rw [padicValRat.pow]
      exact mul_nonneg (by positivity) (u.inverse (inv_ne_zero u.ne))
    rw [show ((constantCoeff a)^h)⁻¹-1 =
      -((constantCoeff a)^h-1)*((constantCoeff a)^h)⁻¹ by
      rw [neg_mul,sub_mul,mul_inv_cancel₀ n,one_mul,neg_sub]]
    exact u.fermat.neg.mul hh

end UnitJet

namespace Logs
variable [Fact p.Prime] (l : Logs p h N a f)
include l

theorem derivative : Bound p 0 N 0 (D f) := by
  have e := l.inverse_integral.mul l.integral.deriv
  rw [←l.deriv,←mul_assoc,PowerSeries.inv_mul_cancel _ l.ne,one_mul] at e
  exact e

theorem zero (j : Window p h m N) : At p 1 (coeff 0 f) := by
  have h₁ := j.high
  have h₂ := j.ram
  apply recover (n:=h) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  rw [coeff_zero_eq_constantCoeff_apply,mul_comm]
  simpa only [sub_sub_cancel] using l.fermat.sub (l.base.mono (by decide : (1:ℤ) ≤ 2))

theorem mul (r : Logs p h N b g) : Logs p h N (a*b) (f+g) := by
  refine ⟨l.toUnitJet.mul r.toUnitJet,?_,?_⟩
  · rw [D_add,D_mul,←l.deriv,←r.deriv]
    ring
  · rw [map_mul,map_add,mul_pow]
    convert (l.base.add r.base).add (l.fermat.mul r.fermat) using 1
    ring

theorem inv : Logs p h N a⁻¹ (-f) := by
  refine ⟨l.toUnitJet.inv,?_,?_⟩
  · have e : D (a*a⁻¹) = 0 := by rw [PowerSeries.mul_inv_cancel _ l.ne,D,derivative_one,mul_zero]
    rw [D_mul,←l.deriv,←mul_assoc,PowerSeries.inv_mul_cancel _ l.ne,one_mul] at e
    apply mul_left_cancel₀ l.nz
    rw [←mul_assoc,PowerSeries.mul_inv_cancel _ l.ne,one_mul,eq_neg_of_add_eq_zero_left e,
      D,map_neg,mul_neg,D]
  · have t := (l.toUnitJet.inv.fermat.mul l.fermat).neg.sub l.base
    rw [constantCoeff_inv,inv_pow] at t
    rw [constantCoeff_inv,inv_pow,map_neg]
    convert t using 1
    · norm_num
    have n := pow_ne_zero h l.ne
    linear_combination inv_mul_cancel₀ n

end Logs

#print axioms UnitJet.logs
#print axioms UnitJet.inverse_integral
#print axioms Logs.derivative
#print axioms Logs.mul
#print axioms Logs.inv
end
end Proofs.Beal.VariableSplitSymbolJetLog
