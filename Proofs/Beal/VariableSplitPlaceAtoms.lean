module

public import Proofs.Beal.VariableSplitPlaceSeven
public import Proofs.Beal.VariableSplitPlaceRoot
public import Proofs.Beal.VariableSplitPlaceBase
import Mathlib.Tactic

/-! # Models for the monomials and signed units in a row -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceAtoms
open VariableR203OrbitUnits (F)
open VariableSplitPlacePrime VariableSplitPlaceData VariableSplitPlaceOrder
open VariableSplitPlaceTame VariableSplitPlaceUniformizer VariableSplitFiltrationTop
open VariableSplitFiltrationReduce VariableSplitSymbolJetPolynomial VariableSplitSymbolJetSymbol
open VariableSplitSymbolJetPlace VariableSplitPlaceRootDigits
open Polynomial
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

def mon (i n : ℕ) := C ((645:ℤ)^i)*U^n
def bin (d : ℤ) (n : ℕ) := 1+C d*U^n
def M (i n : ℕ) := w^i * χ^n

structure Model (u : ℤ[X]) (x : K) : Prop where
  unit : UnitAt data x
  near : Near data (ev data u-x) 56

namespace Model

variable {f g : ℤ[X]} {x y : K}

theorem mul (a : Model f x) (b : Model g y) : Model (f*g) (x*y) := by
  refine ⟨a.unit.mul b.unit,?_⟩
  rw [map_mul,show ev data f*ev data g-x*y =
    (ev data f-x)*ev data g+(ev data g-y)*x by ring]
  exact data.v.map_le_add (a.near.byInt (ev_ok data _)) (b.near.byInt a.unit.int)

theorem pow (a : Model f x) (n : ℕ) : Model (f^n) (x^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact ⟨by simp [UnitAt],by simp [Near]⟩
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul a

theorem poly (a : Model f x) : UnitAt data (ev data f) :=
  near_unit a.unit a.near (by decide)

def entry (a : Model f x) : Entry 29 28 75 :=
  ⟨0,series f,VariableSplitSymbolJetLog.log 28 (series f),
   (unit_of_ev VariableSplitPlaceBase.main a.poly).logs VariableSplitPlaceBase.main⟩

theorem models (a : Model f x) : Models data a.entry x := by
  apply of_poly VariableSplitPlaceBase.main _ a.poly rfl
  change Near data (x/data.π^(0:ℤ)-ev data f) 56
  rw [zpow_zero,div_one,←neg_sub,Near,data.v.map_neg] ; exact a.near

theorem value (a : Model f x) : a.entry.val = form f := by
  change (_:VariableSplitSymbolJetSymbol.L)^(0:ℤ) * form f = _
  rw [zpow_zero,one_mul]

end Model

theorem monomial (i n : ℕ) : Model (mon i n) (M i n) := by
  have a : Model (C (645:ℤ)) w := by
    refine ⟨(unit _).mpr (VariableSplitPlaceSeven.seven.unit (by decide)),?_⟩
    rw [ev_C,Int.cast_ofNat,←neg_sub,Near,data.v.map_neg]
    exact VariableSplitPlaceSeven.diff
  have b : Model U χ :=
    ⟨(unit _).mpr (rep_χ.unit one_ne_zero),VariableSplitPlaceRoot.root⟩
  rw [mon,map_pow]
  exact (a.pow i).mul (b.pow n)

theorem rep (i n : ℕ) : Rep (M i n) ((7:F)^i) := by
  simpa only [one_pow,mul_one,M] using
    ((VariableSplitPlaceSeven.seven.pow i).mul (rep_χ.pow n))

theorem minus (i : ℕ) (hi : ¬7 ∣ i) : Model (bin (-(645^i)) 1) (1-M i 1) := by
  have n : (1:F) - (7:F)^i ≠ 0 := by
    rw [sub_ne_zero,pow_eq_pow_mod i (by decide : (7:F)^7=1)]
    exact (show ∀ k : Fin 7, ¬7 ∣ k.val → (1:F) ≠ 7^k.val by decide)
      ⟨i%7,by omega⟩ (by change ¬7 ∣ i%7; omega)
  refine ⟨(unit _).mpr ((Rep.one.sub (rep i 1)).unit n),?_⟩
  rw [bin,map_neg,neg_mul,←sub_eq_add_neg,←mon,map_sub,map_one,sub_sub_sub_cancel_left,
    ←neg_sub,Near,data.v.map_neg]
  exact (monomial i 1).near

theorem plus (i n : ℕ) : Model (bin (645^i) n) (1+M i n) := by
  have nz : (1:F) + (7:F)^i ≠ 0 := by
    rw [pow_eq_pow_mod i (by decide : (7:F)^7=1)]
    exact (show ∀ k : Fin 7, (1:F)+7^k.val ≠ 0 by decide) ⟨i%7,by omega⟩
  refine ⟨(unit _).mpr ((Rep.one.add (rep i n)).unit nz),?_⟩
  rw [bin,←mon,map_add,map_one,add_sub_add_left_eq_sub]
  exact (monomial i n).near

#print axioms Model.models
#print axioms minus
#print axioms plus

end
end Proofs.Beal.VariableSplitPlaceAtoms
