module

public import Proofs.Beal.VariableR301PlaceBase
public import Proofs.Beal.VariableSplitSymbolJetScaleWedge
import Mathlib.Tactic

/-! # Action on the first digit and the two corrected primitives -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceWeight
open VariableR301PlacePrime VariableR301PlaceData VariableR301PlaceAction
open VariableR301PlaceBase VariableR301PlaceLocal
open VariableSplitFiltrationTop VariableSplitFiltrationReduce
  VariableSplitFiltrationFirst VariableSplitFiltrationLParity
  VariableSplitSymbolJetPolynomial
open Polynomial
open scoped VariableR301GlobalField
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

variable (m : ℕ) (hm : m=7 ∨ m=9)

theorem scale {x : K} (hx : UnitAt data x) (hy : UnitAt data (1-x)) :
    (h m hm).D (σ x) = (3^43:ZMod (43^2))^m * (h m hm).D x := by
  let j := VariableR301PlaceWindow.main m hm
  change VariableSplitSymbolJetFirst.D data j (σ x) =
    (3^43:ZMod (43^2))^m * VariableSplitSymbolJetFirst.D data j x
  simpa only [Int.cast_pow,Int.cast_ofNat] using
    VariableSplitSymbolJetScaleWedge.scale j ram hx hy σ (3^43)
      (by decide) VariableR301PlaceScale.scale VariableR301PlaceBase.preserves

private abbrev A := weight 7 (by decide)

private theorem coefficients (F : ℤ[X]) (n : ℤ) (i : ℕ) :
    (F.comp (C n * X)).coeff i = n^i * F.coeff i := by
  apply Int.cast_injective (α:=ℚ)
  rw [Int.cast_mul,Int.cast_pow,←coeff_series,scaled,PowerSeries.coeff_rescale,coeff_series]

private theorem torsion_unit {x : K} (u : UnitAt data x) :
    R data (A.σ x) = 3*R data x := by
  have form {y : K} (a : UnitAt data y) {F : ℤ[X]} (f : Near data (y-ev data F) (43-1)) :
      R data y = (F.coeff 1 : ZMod 43) / (F.coeff 0 : ZMod 43) := by
    simpa only [zpow_zero,one_mul] using R_formula ram (by decide) 0 a f
  obtain ⟨F,hF⟩ := approximate data (43-1) u.int
  have g := transported_approx (by decide : 0 < 43-1) A.σ (3^43)
    (VariableR301PlaceScale.scale.lower (by decide)) VariableR301PlaceBase.preserves hF
  rw [form u hF,form (A.units u) g,coefficients,coefficients,pow_one,pow_zero,one_mul,
    Int.cast_mul,show (((3^43:ℤ)):ZMod 43)=3 by decide,mul_div_assoc]

private theorem torsion' {x : K} (n : x ≠ 0) :
    R data (A.σ x) = 3*R data x := by
  obtain ⟨i,u,hx,rfl⟩ := VariableSplitFiltrationStep.factor data n
  have t : UnitAt data (data.s A.b) := data.sec A.bn
  have ch : VariableSplitFiltrationStep.Character (R data) := character ram (by decide)
  rw [map_mul,map_zpow₀,A.pi,mul_zpow,mul_right_comm,
    ch (mul_ne_zero (zpow_ne_zero _ data.uniform_ne) (A.units hx).ne)
      (zpow_ne_zero _ t.ne),ch.zpow t.ne,R_unit t,
    (VariableSplitFiltrationFirst.unit ram (by decide)).sec A.bn,mul_zero,add_zero,
    R_val i (A.units hx),R_val i hx,←R_unit (A.units hx),←R_unit hx,torsion_unit hx]

theorem torsion {x : K} (n : x ≠ 0) :
    R data (σ x) = 3*R data x := torsion' n

theorem first {x : K} (n : x ≠ 0) :
    (h m hm).R (σ x) = 3*(h m hm).R x := torsion n

theorem side {x : K} (hx : UnitAt data x) (fixed : σ x = x) :
    VariableSplitSymbolTorsionLift.red ((h m hm).L x) = 0 := by
  have e := congrArg VariableSplitSymbolTorsionLift.red (scales m hm hx)
  rw [fixed,map_mul,map_pow,map_pow,map_ofNat] at e
  exact (mul_eq_zero.mp (show ((3^43:ZMod 43)^(m-1)-1) *
    VariableSplitSymbolTorsionLift.red ((h m hm).L x) = 0 by
      rw [sub_mul,one_mul,←e,sub_self])).resolve_left
        (by rcases hm with rfl|rfl <;> decide)

#print axioms scale
#print axioms torsion
#print axioms first
#print axioms side
end
end Proofs.Beal.VariableR301PlaceWeight
