module

public import Proofs.Beal.VariableSplitFiltrationTorsion
import Mathlib.Tactic

/-! # The torsion character

Extend the first unit coordinate by setting its value on the
uniformizer to zero. It is normalized on any unit ζ congruent to
1+π modulo π² and vanishes on the second principal units.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationFirst
open Polynomial VariableSplitFiltrationTop VariableSplitFiltrationResidue
  VariableSplitFiltrationReduce VariableSplitFiltrationLift
  VariableSplitFiltrationCoordinates VariableSplitFiltrationTorsion
  VariableSplitFiltrationLog VariableSplitFiltrationStep
noncomputable section
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
  {P : Place K p} {x a : K} {F : ℤ[X]} {U : (ZMod p)[X]}

def R (P : Place K p) : K → ZMod p := extend P (linear P) 0

theorem unit (ram : P.π^(p-1)= -(p:K)) (large : 3<p) :
    UnitChar P (linear P) where
  mul := linear_mul_unit ram large
  sec := linear_scalar ram large

theorem character (ram : P.π^(p-1)= -(p:K)) (large : 3<p) :
    Character (R P) := extend_character (unit ram large) _

theorem R_unit (ha : UnitAt P a) : R P a=linear P a := extend_unit _ _ ha

theorem R_val (k : ℤ) (ha : UnitAt P a) : R P (P.π^k*a)=linear P a := by
  rw [R,extend_val _ _ k ha,mul_zero,add_zero]

theorem R_nat (k : ℕ) (ha : UnitAt P a) : R P (P.π^k*a)=linear P a := by
  rw [R,extend_nat _ _ k ha,mul_zero,add_zero]

theorem uniform (ram : P.π^(p-1)= -(p:K)) (large : 3<p) : R P P.π=0 := by
  simpa [(unit ram large).one] using R_nat 1 (show UnitAt P 1 by simp [UnitAt])

theorem R_formula (ram : P.π^(p-1)= -(p:K)) (large : 3<p) (k : ℤ)
    (ha : UnitAt P a) (h : Near P (a-ev P F) (p-1)) :
    R P (P.π^k*a) = (F.coeff 1 : ZMod p) / (F.coeff 0 : ZMod p) := by
  have e := reduce_eq ram h
  rw [convert_eq] at e
  rw [R_val k ha,linear_eq large ha.int e,coeff_map,coeff_map]
  rfl

theorem normal (ram : P.π^(p-1)= -(p:K)) (large : 3<p)
    (delta : Near P (x-1-P.π) 2) : R P x=1 := by
  have u : Near P P.π 1 := by simpa using P.power 1
  have y : 0≤P.v (1+P.π) := P.v.map_le_add (by simp) u.int
  have z : Near P (x-1) 1 := by
    simpa using VariableSplitFiltrationPower.add (delta.lower (show 1≤2 by decide)) u
  have hx : UnitAt P x := Principal.unit (by
    simpa [Principal] using VariableSplitFiltrationPower.neg z)
  have d : Near P (x-(1+P.π)) 2 := by rw [←sub_sub];exact delta
  have a : reduce P (1+P.π)=image p (1+X) := by
    rw [reduce_add ram (by simp) u.int,reduce_one ram,reduce_pi ram,map_add,map_one]
  rw [R_unit hx,difference ram large hx.int y d,linear_eq large y a]
  simp [coeff_one]

theorem close (ram : P.π^(p-1)= -(p:K)) (large : 3<p)
    (h : Near P (x-1) 2) : R P x=0 := by
  have hx : UnitAt P x := Principal.unit (by
    simpa [Principal] using VariableSplitFiltrationPower.neg (h.lower (show 1≤2 by decide)))
  rw [R_unit hx,difference ram large hx.int (by simp) h,(unit ram large).one]

theorem deep (large : 3<p) (ha : UnitAt P a)
    (e : reduce P a=image p (C (P.r a)*U)) (u : U.coeff 0=1) (i : ℕ) :
    R P (P.π^(p+i)*a) = (logarithm U).coeff 1 := by
  rw [R_nat _ ha,normalized large ha e u]

#print axioms character
#print axioms normal
#print axioms close
#print axioms R_formula
#print axioms deep
end
end Proofs.Beal.VariableSplitFiltrationFirst
