module

public import Proofs.Beal.VariableR301UnitFormalBase
public import Proofs.Beal.VariableR301UnitFormalIntegral
public import Proofs.Beal.VariableSplitSymbolJetScaleWedge
public import Proofs.Beal.VariableR301PlaceBase
public import Proofs.Beal.VariableR301FlatRoot
import Mathlib.Tactic

/-! # The two local digits control all signed radical choices -/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitFormalWeights
open VariableR301PlacePrime VariableR301PlaceLocal VariableR301PlaceBase
open VariableR301PlaceData (data weight)
open VariableR301PlaceAction (σ)
open VariableR301PlaceWindow (main)
open VariableR301UnitClosed VariableR301UnitFormalIntegral
open VariableR301UnitFormalTeich VariableR301UnitFormalScale VariableR301UnitFormalBase
open VariableSplitFiltrationTop VariableSplitFiltrationReduce
  VariableSplitFiltrationFirst VariableSplitFiltrationLParity VariableSplitSymbolJetPolynomial
open VariableR301BranchUnit (D)
open VariableR301Centered (Good)
open Polynomial
open scoped VariableR301GlobalField
local notation "E" => VariableOrbitUnits.E 301
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable (m : ℕ) (hm : Good m)
local notation "action" => weight m (odd m hm)

theorem scale : Scale (h m hm) := by
  refine ⟨kill m hm,fun v => scales m hm (units hm v).1,fun v => scales m hm (units hm v).2,?_⟩
  intro v
  obtain ⟨a,b⟩ := units hm v
  change VariableSplitSymbolJetFirst.D data (main m hm) (σ (arg m ι v)) =
    (3^43:ZMod (43^2))^m * VariableSplitSymbolJetFirst.D data (main m hm) (arg m ι v)
  simpa only [Int.cast_pow,Int.cast_ofNat] using
    VariableSplitSymbolJetScaleWedge.scale (main m hm) ram a b σ (3^43)
      (by decide) VariableR301PlaceScale.scale preserves

private theorem coefficients (F : ℤ[X]) (n : ℤ) (i : ℕ) :
    (F.comp (C n * X)).coeff i = n^i * F.coeff i := by
  apply Int.cast_injective (α:=ℚ)
  rw [Int.cast_mul,Int.cast_pow,←coeff_series,scaled,PowerSeries.coeff_rescale,coeff_series]

theorem torsion_unit {x : K} (u : UnitAt data x) :
    R data (σ x) = 3*R data x := by
  have form {y : K} (a : UnitAt data y) {F : ℤ[X]} (f : Near data (y-ev data F) (43-1)) :
      R data y = (F.coeff 1 : ZMod 43) / (F.coeff 0 : ZMod 43) := by
    simpa only [zpow_zero,one_mul] using R_formula ram (by decide) 0 a f
  obtain ⟨F,hF⟩ := approximate data (43-1) u.int
  have g := transported_approx (by decide : 0 < 43-1) σ (3^43)
    (VariableR301PlaceScale.scale.lower (by decide)) preserves hF
  rw [form u hF,form (unit_auto σ preserves u) g,coefficients,coefficients,pow_one,pow_zero,one_mul,
    Int.cast_mul,show (((3^43:ℤ)):ZMod 43)=3 by decide,mul_div_assoc]

theorem torsion {x : K} (n : x ≠ 0) :
    R data ((action).σ x) = 3*R data x := by
  obtain ⟨i,u,hx,rfl⟩ := VariableSplitFiltrationStep.factor data n
  have t : UnitAt data (data.s (action).b) := data.sec (action).bn
  have ch : VariableSplitFiltrationStep.Character (R data) := character ram (by decide)
  rw [map_mul,map_zpow₀,(action).pi,mul_zpow,mul_right_comm,
    ch (mul_ne_zero (zpow_ne_zero _ data.uniform_ne) ((action).units hx).ne)
      (zpow_ne_zero _ t.ne),ch.zpow t.ne,R_unit t,
    (VariableSplitFiltrationFirst.unit ram (by decide)).sec (action).bn,mul_zero,add_zero,
    R_val i ((action).units hx),R_val i hx,←R_unit ((action).units hx),←R_unit hx]
  exact torsion_unit hx

theorem lifted : Lifted (h m hm) (canonical (h m hm)) := by
  apply VariableR301UnitFormalTeich.lifted
  intro x hx
  rw [(h m hm).ext]
  exact torsion m hm ((map_ne_zero_iff ι ι.injective).mpr hx)

theorem side : VariableSplitSymbolTorsionLift.red ((h m hm).L (ι (D:E))) = 0 := by
  have e := congrArg VariableSplitSymbolTorsionLift.red (scales m hm target)
  rw [fixed,map_mul,map_pow,map_pow,map_ofNat] at e
  exact (mul_eq_zero.mp (show ((3^43:ZMod 43)^(m-1)-1) *
    VariableSplitSymbolTorsionLift.red ((h m hm).L (ι (D:E))) = 0 by
      rw [sub_mul,one_mul,←e,sub_self])).resolve_left (by rcases hm with rfl|rfl <;> decide)

theorem nonzero (nz : base (h m hm) (canonical (h m hm)) ≠ 0) : (h m hm).Nonzero Ω := by
  obtain ⟨t,e⟩ := VariableR301FlatRoot.root hm
  exact VariableR301UnitFormalBase.nonzero hm (lifted m hm) (scale m hm) Ω (t:=t) e.symm
    (side m hm) nz

#print axioms scale
#print axioms lifted
#print axioms side
#print axioms nonzero

end
end Proofs.Beal.VariableR301UnitFormalWeights
