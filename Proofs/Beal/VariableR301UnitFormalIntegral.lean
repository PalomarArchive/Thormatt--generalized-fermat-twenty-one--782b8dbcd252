module

public import Proofs.Beal.VariableR301UnitClosed
public import Proofs.Beal.VariableR301PlaceData
public import Proofs.Beal.VariableSplitSymbolInertia
import Mathlib.Tactic

/-! # Integrality of the signed row arguments and the side term at four -/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitFormalIntegral
open NumberField IsDedekindDomain VariableR301PlacePrime VariableR301PlaceOrder
open VariableR301PlaceData (data)
open VariableR301PlaceAction (σ)
open VariableR301UnitAction (b)
open VariableR301UnitClosed VariableR301UnitObstruction
open VariableSplitFiltrationTop
open VariableR301Admissible (z)
open VariableR301BranchUnit (D D_eq)
open VariableR301Centered (Good)
open scoped VariableR301GlobalField
local notation "E" => VariableOrbitUnits.E 301
local notation "O" => VariableOrbitUnits.O 301
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

theorem away : (7:O) ∉ place.asIdeal := by
  change (7:O) ∉ RingHom.ker red
  rw [RingHom.mem_ker,map_ofNat]
  decide

theorem units {m : ℕ} (hm : Good m) (v : J m) :
    UnitAt data (arg m ι v) ∧ UnitAt data (1-arg m ι v) := by
  obtain ⟨d,i⟩ := v
  obtain ⟨u,t,e⟩ := VariableSplitSymbolInertia.pullback (b d).toRingEquiv place
  have hu : (7:O) ∉ u.asIdeal := by rw [t,map_ofNat];exact away
  obtain ⟨hi,hj,hij,_⟩ := valid_row hm i
  have p : u.valuation E (A m i) = 1 ∧ u.valuation E (1-A m i) = 1 :=
    VariableR301UnitTarget.local_units E u hu _ _ _ hi hj hij
  change ord (ι (b d (A m i))) = 0 ∧ ord (1-ι (b d (A m i))) = 0
  rw [show 1-ι (b d (A m i)) = ι (b d (1-A m i)) by rw [map_sub,map_one,map_sub,map_one],
    unit,unit,v_field,v_field]
  exact ⟨(e _).trans p.1,(e _).trans p.2⟩

theorem seventh (i : ℕ) (hi : ¬7 ∣ i) : UnitAt data (ι (1-z^i)) := by
  change ord _=0
  rw [unit,v_field]
  exact VariableR301UnitTarget.H_unit E place away i hi

theorem target : UnitAt data (ι (D:E)) := by
  rw [D_eq,map_mul,map_mul,map_pow,map_pow]
  have one := seventh 1 (by decide)
  rw [pow_one] at one
  have p {x : K} (u : UnitAt data x) (n : ℕ) : UnitAt data (x^n) := by
    rw [UnitAt,data.v.map_pow,show data.v x=0 from u,smul_zero]
  exact (one.mul (p (seventh 2 (by decide)) 36)).mul (p (seventh 4 (by decide)) 6)

theorem fixed : σ (ι (D:E)) = ι (D:E) := by
  rw [VariableR301PlaceAction.action,D_eq]
  have e : VariableR301GlobalField.tameGal z = z := VariableR301GlobalField.tame_z
  simp only [map_mul,map_sub,map_one,map_pow,e]

#print axioms units
#print axioms target
#print axioms fixed

end
end Proofs.Beal.VariableR301UnitFormalIntegral
