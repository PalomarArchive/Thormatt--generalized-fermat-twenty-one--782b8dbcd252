module

public import Proofs.Beal.VariableR301DefectLocal
public import Proofs.Beal.VariableR301DefectSign
public import Proofs.Beal.VariableR301DefectInflate
import Mathlib.Tactic

/-! # One weighted test suffices for all branches and all sample fields -/

@[expose] public section
namespace Proofs.Beal.VariableR301DefectBlocked
open VariableR301DefectPlaces (Refute)
open VariableR301DefectLocal (extract compat lift_test InjectiveWeight)
open VariableR301DefectAway (Detection)
open VariableR301DepthChoice (I base)
open VariableR301Admissible (β)
open VariableR301Centered (Good)
open VariableCusp (Branch)
open VariableAmbient (T)
open scoped VariableR301GlobalField VariableAmbient VariableWitt
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable (M : Type) [Field M] [Finite M] [CharP M 43] {m : ℕ} (hm : Good m) (br : Branch)
include hm

theorem refute : Refute M m br := by
  intro L _ _ _ _ τ u R f ext hR comm comp test solution
  obtain ⟨x,n,hx,sign,hn,rel,one,second,four⟩ := extract M τ u R f br solution
  have inj : InjectiveWeight M m := fun _ => VariableR301DefectInflate.inflate M hm
  exact VariableR301DefectSign.class_excluded (τ:=τ) (u:=u) (R:=R)
    (f:=(VariableR301PlaceWitt.g M).comp f) (σ:=VariableR301WittPlaces.tame M)
    hm ext hR comm (compat M u f comp) (lift_test M τ u f comp inj test)
    br x hx sign hn rel one second four

theorem blocked (i : ZMod 43 →+* M) (detect : Detection m) :
    VariableSplitTameArithmetic.Blocked (K := fun _ : I => T 43 M) 43 (β br)
      (base i) (VariableR301Centered.T m) :=
  VariableR301DefectPlaces.select M hm i br detect (refute M hm br)

#print axioms refute
#print axioms blocked

end
end Proofs.Beal.VariableR301DefectBlocked
