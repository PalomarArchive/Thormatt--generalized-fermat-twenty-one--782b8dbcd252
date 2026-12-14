module

public import Proofs.Beal.VariableSplitUnitFormalBase
public import Proofs.Beal.VariableSplitPlaceScale
public import Proofs.Beal.VariableSplitPlaceParity
import Mathlib.Tactic

/-! # Local units for all 56 translates of the 130 rows

Pull the chosen prime back through the translating automorphism.
The seventh-root factors remain units there, giving both entries
at every index and the side term D₄ at the original place.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitFormalIntegral
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceOrder
  VariableSplitPlaceData VariableSplitUnitAction VariableSplitUnitClosed
  VariableSplitUnitObstruction VariableSplitFiltrationTop
open VariableSplitUnitTarget (D4 D4_value)
open IsDedekindDomain NumberField
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

theorem away : (7:O) ∉ place.asIdeal := by
  change (7:O) ∉ RingHom.ker red
  rw [RingHom.mem_ker,map_ofNat]
  decide

theorem units (v : J) : UnitAt data (arg ι v) ∧ UnitAt data (1-arg ι v) := by
  obtain ⟨d,i⟩ := v
  obtain ⟨u,t,e⟩ := VariableSplitSymbolInertia.pullback (b d).toRingEquiv place
  have hu : (7:O) ∉ u.asIdeal := by rw [t,map_ofNat];exact away
  obtain ⟨hi,hj,hij,_⟩ := valid_row i
  have p : u.valuation E (A i) = 1 ∧ u.valuation E (1-A i) = 1 :=
    VariableSplitUnitTarget.local_units E u hu _ _ _ hi hj hij
  change ord (ι (b d (A i))) = 0 ∧ ord (1-ι (b d (A i))) = 0
  rw [show 1-ι (b d (A i)) = ι (b d (1-A i)) by rw [map_sub,map_one,map_sub,map_one],
    unit,unit,v_field,v_field]
  exact ⟨(e _).trans p.1,(e _).trans p.2⟩

theorem seventh (i : ℕ) (hi : ¬7 ∣ i) :
    UnitAt data (ι (1-z^i)) := by
  change ord _=0
  rw [unit,v_field]
  exact VariableSplitUnitTarget.H_unit E place away i hi

theorem target : UnitAt data (ι (D4:E)) := by
  rw [D4_value,map_div₀,map_mul,map_pow,map_pow,map_pow]
  have one := seventh 1 (by decide)
  rw [pow_one] at one
  have p {x : K} (u : UnitAt data x) (n : ℕ) : UnitAt data (x^n) := by
    rw [UnitAt,data.v.map_pow,show data.v x=0 from u,smul_zero]
  exact ((p (seventh 4 (by decide)) 4).mul (p (seventh 2 (by decide)) 2)).div (p one 6)

theorem fixed : weight.σ (ι (D4:E)) = ι (D4:E) := by
  rw [←compatible,D4_value,map_div₀ (b s),map_mul (b s),map_pow (b s),map_pow (b s),map_pow (b s)]
  rw [map_sub (b s),map_sub (b s),map_sub (b s),map_one,
    map_pow (b s) z 4,map_pow (b s) z 2,b_z,ite_eq_left (show s.1.toAdd=0 from rfl)]

#print axioms units
#print axioms target
#print axioms fixed
end
end Proofs.Beal.VariableSplitUnitFormalIntegral
