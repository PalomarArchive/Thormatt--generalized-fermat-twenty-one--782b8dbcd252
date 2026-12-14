module

public import Proofs.Beal.VariableSplitUnitFormalIntegral
public import Proofs.Beal.VariableSplitSymbolJetScaleWedge
public import Proofs.Beal.VariableSplitPlaceBase
import Mathlib.Tactic

/-! # The actual 260-term arithmetic test

The first local character transforms by two on all nonzero inputs.
The two lifted coordinates transform by the eighteenth and nineteenth
powers of its Teichmüller lift on the unit pairs in the certificate.
The fixed side term therefore disappears.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitFormalWeights
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceData
  VariableSplitPlaceLocal VariableSplitPlaceBase VariableSplitUnitClosed
  VariableSplitUnitFormalIntegral VariableSplitUnitFormalTeich
  VariableSplitUnitFormalScale VariableSplitUnitFormalBase
open VariableSplitFiltrationTop VariableSplitFiltrationReduce
  VariableSplitFiltrationFirst VariableSplitFiltrationLParity
  VariableSplitSymbolJetPolynomial
open VariableSplitUnitTarget (D4)
open Polynomial
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

theorem preserves (x : K) (hx : 0≤data.v x) : 0≤data.v (weight.σ x) :=
  (VariableSplitPlaceOrder.integral _).mpr
    ((VariableSplitPlaceAction.isometry x).trans_le ((VariableSplitPlaceOrder.integral _).mp hx))

theorem scale : Scale h := by
  refine ⟨kill,fun v => scales (units v).1,fun v => scales (units v).2,?_⟩
  intro v
  obtain ⟨a,b⟩ := units v
  change VariableSplitSymbolJetFirst.D data main (weight.σ (arg ι v)) =
    (2^29:ZMod (29^2))^19 * VariableSplitSymbolJetFirst.D data main (arg ι v)
  simpa only [Int.cast_pow,Int.cast_ofNat] using
    VariableSplitSymbolJetScaleWedge.scale main ram a b weight.σ (2^29)
      (by decide) VariableSplitPlaceScale.scale preserves

private theorem coefficients (F : ℤ[X]) (n : ℤ) (i : ℕ) :
    (F.comp (C n * X)).coeff i = n^i * F.coeff i := by
  apply Int.cast_injective (α:=ℚ)
  rw [Int.cast_mul,Int.cast_pow,←coeff_series,scaled,PowerSeries.coeff_rescale,coeff_series]

theorem torsion_unit {x : K} (u : UnitAt data x) :
    R data (weight.σ x) = 2*R data x := by
  have form {y : K} (a : UnitAt data y) {F : ℤ[X]} (f : Near data (y-ev data F) (29-1)) :
      R data y = (F.coeff 1 : ZMod 29) / (F.coeff 0 : ZMod 29) := by
    simpa only [zpow_zero,one_mul] using R_formula ram (by decide) 0 a f
  obtain ⟨F,hF⟩ := approximate data (29-1) u.int
  have g := transported_approx (by decide : 0 < 29-1) weight.σ (2^29)
    (VariableSplitPlaceScale.scale.lower (by decide)) preserves hF
  rw [form u hF,form (weight.units u) g,coefficients,coefficients,pow_one,pow_zero,one_mul,
    Int.cast_mul,show (((2^29:ℤ)):ZMod 29)=2 by decide,mul_div_assoc]

theorem torsion {x : K} (n : x ≠ 0) :
    R data (weight.σ x) = 2*R data x := by
  obtain ⟨i,u,hx,rfl⟩ := VariableSplitFiltrationStep.factor data n
  have t : UnitAt data (data.s weight.b) := data.sec weight.bn
  have ch : VariableSplitFiltrationStep.Character (R data) := character ram (by decide)
  rw [map_mul,map_zpow₀,weight.pi,mul_zpow,mul_right_comm,
    ch (mul_ne_zero (zpow_ne_zero _ data.uniform_ne) (weight.units hx).ne)
      (zpow_ne_zero _ t.ne),ch.zpow t.ne,R_unit t,
    (VariableSplitFiltrationFirst.unit ram (by decide)).sec weight.bn,mul_zero,add_zero,
    R_val i (weight.units hx),R_val i hx,←R_unit (weight.units hx),←R_unit hx,torsion_unit hx]

theorem lifted : Lifted h (canonical h) := by
  apply VariableSplitUnitFormalTeich.lifted
  intro x hx
  rw [compatible]
  exact torsion ((map_ne_zero_iff ι ι.injective).mpr hx)

theorem side : VariableSplitSymbolTorsionLift.red (h.L (ι (D4:E))) = 0 := by
  have e := congrArg VariableSplitSymbolTorsionLift.red (scales target)
  rw [fixed,map_mul,map_pow,map_pow,map_ofNat] at e
  exact (mul_eq_zero.mp (show ((2^29:ZMod 29)^18-1) *
    VariableSplitSymbolTorsionLift.red (h.L (ι (D4:E))) = 0 by
      rw [sub_mul,one_mul,←e,sub_self])).resolve_left (by decide)

theorem nonzero (nz : base h (canonical h) ≠ 0) : h.Nonzero Ω := by
  obtain ⟨t,e⟩ := radical
  exact VariableSplitUnitFormalBase.nonzero lifted scale Ω (t:=t) e.symm side nz

#print axioms scale
#print axioms lifted
#print axioms side
#print axioms nonzero

end
end Proofs.Beal.VariableSplitUnitFormalWeights
