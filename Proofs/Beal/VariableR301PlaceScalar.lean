module

public import Proofs.Beal.VariableR301PlacePadic
public import Proofs.Beal.VariableAmbient
import Mathlib.Tactic

/-! # Witt coefficients and the chosen seventh root -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceScalar
open VariableR301PlacePrime VariableR301PlaceTame
open VariableR301PlacePadic
open VariableWitt hiding K
open VariableAmbient hiding incl
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
open scoped VariableR301GlobalField VariableOrbitUnits
local notation "E" => VariableOrbitUnits.E 301
local notation "O" => VariableOrbitUnits.O 301
local notation "gen" => VariableOrbitUnits.gen 301
local instance : CharZero K := charZero_of_injective_ringHom ι.injective

/-- The unramified coefficient field of residue degree one is ℚ_[43]. -/
def coeff : U 43 F ≃+* ℚ_[43] :=
  IsFractionRing.ringEquivOfRingEquiv (WittVector.equiv 43)

def scalar : U 43 F →+* K := j.comp coeff.toRingHom
def base : W 43 F →+* K := scalar.comp (algebraMap (W 43 F) (U 43 F))

theorem base_eq (x : W 43 F) : base x = j (WittVector.equiv 43 x : ℚ_[43]) := by
  change j (coeff ((algebraMap (W 43 F) (U 43 F)) x)) = _
  rw [coeff,IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

theorem base_bound (x : W 43 F) : V (base x) ≤ 1 := by
  rw [base_eq]
  exact integral _

theorem base_residue (x : W 43 F) : Rep (base x) (ρ 43 F x) := by
  let n := (ρ 43 F x).val
  have h : (n:F) = ρ 43 F x := ZMod.natCast_zmod_val _
  have g : Rep (n:K) (ρ 43 F x) := by
    rw [←h]
    simpa only [map_natCast] using Rep.of_O (n:O)
  obtain ⟨a,ha⟩ := (kernel 43 F (x-n)).mp (by rw [map_sub,map_natCast,h,sub_self])
  apply g.near
  rw [←map_natCast base n,←map_sub,ha,map_mul,map_natCast,map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (base_bound a)) small

/-- The chosen place sends the seventh root to 4. The Teichmüller lift
of 4 has exactly that residue and is a 42nd root of unity. -/
theorem base_Z : base (liftRoot 43 (4:F)) = w := by
  rw [VariableR301PlaceTeich.seventh]
  apply VariableR301PlaceTeich.eq (base_residue (liftRoot 43 (4:F))) (by decide)
  rw [←map_pow,←liftRoot_pow,show (4:F)^42 = 1 by decide,liftRoot,map_one,map_one]

#print axioms base_residue
#print axioms base_Z

end
end Proofs.Beal.VariableR301PlaceScalar
