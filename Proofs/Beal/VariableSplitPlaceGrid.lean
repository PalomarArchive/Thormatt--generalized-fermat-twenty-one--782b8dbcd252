module

public import Proofs.Beal.VariableSplitUnitFormalWeights
public import Proofs.Beal.VariableSplitPlaceAtoms
import Mathlib.Tactic

/-! # Seven slopes for the real first coordinate

At a nontrivial seventh root the logarithmic slope of the factor is
−w a/(1−w). Centering removes a/2. At the trivial seventh root
simultaneous inversion and odd weight force zero directly.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceGrid
open VariableSplitPlacePrime VariableSplitPlaceData VariableSplitPlaceLocal
  VariableSplitPlaceBase VariableSplitPlaceAtoms VariableSplitPlaceRootDigits
  VariableSplitUnitFormalTeich VariableSplitUnitFormalDigit
  VariableSplitUnitAnchor VariableSplitUnitReal VariableSplitFiltrationTop
  VariableSplitFiltrationReduce
open VariableSplitUnitFormalWeights (lifted)
open Polynomial
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

def slope (i : ℕ) := ([0,20,12,10,19,17,9] : List ℕ)[i%7]?.getD 0

def grid (i a : ℕ) : ℕ := ((slope i * a)%29)^29 % 841

private theorem zero (a : R) : canonical h 0 a = 0 := by
  have t (n : ℕ) : canonical h 0 (2^n*a) = k^n * canonical h 0 a := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_mul,one_mul]
    | succ n ih => rw [pow_succ',mul_assoc,lifted.step,ih,pow_succ' k n,mul_assoc]
  have z := t 14
  rw [show (2:R)^14= -1 by decide,show k^14= -1 by decide,neg_one_mul,neg_one_mul,
    show canonical h 0 (-a) = canonical h 0 a by simpa using lifted.symm 0 a] at z
  let Z := ZMod (29^2)
  calc
    _ = (421:Z) * (2 * canonical h 0 a) := by
      rw [←mul_assoc,show (421:Z)*2=1 by decide,one_mul]
    _ = 0 := by rw [two_mul,show canonical h 0 a + canonical h 0 a = 0 from neg_eq_iff_add_eq_zero.mp z.symm,mul_zero]

private theorem leading (n : ℕ) : (U^n).coeff 0 = 1 ∧ (U^n).coeff 1 = n := by
  have l (F : ℤ[X]) : F.coeff 1=(derivative F).eval 0 := by
    rw [←coeff_zero_eq_eval_zero,coeff_derivative]
    simp
  induction n with
  | zero => rw [pow_zero,coeff_one,coeff_one];decide
  | succ n ih =>
    rw [pow_succ,mul_coeff_zero,ih.1,first.1,l,derivative_mul,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_mul,←l,←l,←coeff_zero_eq_eval_zero,
      ←coeff_zero_eq_eval_zero,ih.1,ih.2,first.1,first.2]
    simp

theorem first_coordinate (i n : ℕ) (hi : ¬7 ∣ i) :
    h.R (1-M i n) = -(7^i : R) * n / (1-7^i) := by
  have nz : (1:R) - (7:R)^i ≠ 0 := by
    rw [sub_ne_zero,pow_eq_pow_mod i (by decide : (7:R)^7=1)]
    exact (show ∀ k : Fin 7, ¬7 ∣ k.val → (1:R) ≠ 7^k.val by decide)
      ⟨i%7,by omega⟩ (by change ¬7 ∣ i%7; omega)
  have u : UnitAt data (1-M i n) := (VariableSplitPlaceOrder.unit _).mpr
    ((VariableSplitPlaceTame.Rep.one.sub (rep i n)).unit nz)
  have e : Near data (1-M i n-ev data (1-mon i n)) (29-1) := by
    rw [map_sub,map_one,sub_sub_sub_cancel_left]
    exact (VariableSplitPlaceAtoms.monomial i n).near.lower (by decide)
  have b := VariableSplitFiltrationFirst.R_formula ram (by decide) 0 u e
  rw [zpow_zero,one_mul,mon,coeff_sub,coeff_sub,coeff_one,coeff_one,coeff_C_mul,coeff_C_mul,
    (leading n).1,(leading n).2,mul_one,Int.cast_sub,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,show (645:R)=7 by decide] at b
  change VariableSplitFiltrationFirst.R data _ = _
  simpa only [ite_true,ite_false,one_ne_zero,zero_sub,Int.cast_zero,Int.cast_one,neg_mul] using b

theorem real_value (i : S) (a : R) :
    canonical h i a = ω ((slope i.val : R)*a) := by
  classical
  by_cases hi : i=0
  · subst i
    rw [zero,show slope (0:S).val=0 by decide,Nat.cast_zero,zero_mul]
    decide
  have n : ¬7 ∣ i.val := by rw [←ZMod.natCast_eq_zero_iff,ZMod.natCast_zmod_val];exact hi
  have ne : 1-W i a ≠ 0 := VariableSplitUnitTarget.minus_ne _ _ n
  rw [canonical,real,torsion_ξ,mul_one,torsion,ite_eq_right ne,map_sub,map_one]
  have e : ι (W i a) = M i.val a.val := by rw [W,map_mul,map_pow ι VariableSplitUnitAction.z i.val,map_pow ι VariableSplitUnitAction.ξ a.val]; rfl
  rw [e,first_coordinate _ _ n,ZMod.natCast_zmod_val]
  have d : -(7^i.val:R)/(1-7^i.val) - 1/2 = slope i.val :=
    (show ∀ j:S, j≠0 → -(7^j.val:R)/(1-7^j.val) - 1/2 = slope j.val by decide +kernel) i hi
  rw [←d]
  congr 1
  ring

theorem read (i a : ℕ) : canonical h i a = (grid i a : ZMod (29^2)) := by
  rw [real_value,ω,grid,ZMod.val_natCast,show slope (i%7)=slope i by simp [slope],←Nat.cast_mul,
    ZMod.val_natCast,show 841=29^2 from rfl,ZMod.natCast_mod,Nat.cast_pow]

#print axioms first_coordinate
#print axioms read
end
end Proofs.Beal.VariableSplitPlaceGrid
