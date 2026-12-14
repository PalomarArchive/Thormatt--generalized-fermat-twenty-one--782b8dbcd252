module

public import Proofs.Beal.VariableSplitWittPadic
public import Proofs.Beal.VariableAmbient
import Mathlib.Tactic

/-! # Witt coefficients and the chosen seventh root -/

@[expose] public section
namespace Proofs.Beal.VariableSplitWittScalar
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceTame
open VariableSplitWittPadic
open VariableWitt hiding K
open VariableAmbient hiding incl
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : CharZero K := charZero_of_injective_ringHom ι.injective

/-- The unramified coefficient field of residue degree one is ℚ_[29]. -/
def coeff : U 29 F ≃+* ℚ_[29] :=
  IsFractionRing.ringEquivOfRingEquiv (WittVector.equiv 29)

def scalar : U 29 F →+* K := j.comp coeff.toRingHom
def base : W 29 F →+* K := scalar.comp (algebraMap (W 29 F) (U 29 F))

theorem base_eq (x : W 29 F) : base x = j (WittVector.equiv 29 x : ℚ_[29]) := by
  change j (coeff ((algebraMap (W 29 F) (U 29 F)) x)) = _
  rw [coeff,IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

theorem base_bound (x : W 29 F) : V (base x) ≤ 1 := by
  rw [base_eq]
  exact integral _

theorem base_residue (x : W 29 F) : Rep (base x) (ρ 29 F x) := by
  let n := (ρ 29 F x).val
  have h : (n:F) = ρ 29 F x := ZMod.natCast_zmod_val _
  have g : Rep (n:K) (ρ 29 F x) := by
    rw [←h]
    simpa only [map_natCast] using Rep.of_O (n:O)
  obtain ⟨a,ha⟩ := (kernel 29 F (x-n)).mp (by rw [map_sub,map_natCast,h,sub_self])
  apply g.near
  rw [←map_natCast base n,←map_sub,ha,map_mul,map_natCast,map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (base_bound a)) small

/-- The chosen place sends the seventh root to 7. The Teichmüller lift
of 7 has exactly that residue and is a 28th root of unity. -/
theorem base_Z : base (liftRoot 29 (7:F)) = w := by
  rw [VariableSplitPlaceTeich.seventh]
  apply VariableSplitPlaceTeich.eq (base_residue (liftRoot 29 (7:F))) (by decide)
  rw [←map_pow,←liftRoot_pow,show (7:F)^28 = 1 by decide,liftRoot,map_one,map_one]

#print axioms base_residue
#print axioms base_Z

end
end Proofs.Beal.VariableSplitWittScalar
