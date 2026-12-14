module

public import Proofs.Beal.VariableR301UnitLocalTest
public import Proofs.Beal.VariableR301NextClass
public import Proofs.Beal.VariableR301DefectDescent
public import Proofs.Beal.VariableR301PlaceSmall
import Mathlib.Tactic

/-! # Both arithmetic obstructions from nonvanishing of the local residues -/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitDetection
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableR301PlaceBase (h)
open VariableR301PlaceLocal (Ω)
open VariableR301PlaceSmall (small)
open VariableR301Centered (Good)
open VariableR301UnitAction (s jIndex b_s b_j)
open VariableR301UnitObstruction (detects)
open VariableR301UnitBoundary (exterior)
open VariableR301UnitLocalTest (localTest)
open VariableR301DefectAway (Detection)
open scoped VariableR301GlobalField

theorem detection (m : ℕ) (hm : Good m) (nz : (h m hm).Nonzero Ω) : Detection m := by
  intro L _ _ _ _ τ x u R f ne nx hx rot ext _ _ _ hf _
  let _ : CharZero VariableR301PlacePrime.K :=
    charZero_of_injective_ringHom VariableR301PlacePrime.ι.injective
  have hs := ext s
  have hj := ext jIndex
  rw [b_s] at hs
  rw [b_j] at hj
  refine detects hm u ext ne ?_ nx hx rot (exterior hm) (h m hm).additive
    (localTest hm (h m hm) (small m hm) nz u ext f hf hx)
  intro w v
  exact VariableR301NextClass.unique hm ne hs hj

theorem integer_excluded (test : ∀ (m : ℕ) (hm : Good m), (h m hm).Nonzero Ω)
    {a b c : ℤ} (nonzero : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1)
    (eq : a^7+b^7=c^43) : False :=
  VariableR301DefectDescent.excluded (fun m hm => detection m hm (test m hm)) nonzero prim eq

#print axioms detection
#print axioms integer_excluded

end
end Proofs.Beal.VariableR301UnitDetection
