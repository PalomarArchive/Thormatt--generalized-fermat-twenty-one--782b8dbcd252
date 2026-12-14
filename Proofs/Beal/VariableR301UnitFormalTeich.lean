module

public import Proofs.Beal.VariableR301UnitFormalDigit
import Mathlib.Tactic

/-! # Equivariant lifts of the real torsion coordinate modulo 1849

Only the generator ξ ↦ ξ³ is needed. The canonical lift by the 43rd
power is one choice. Subsequent formulas permit any symmetric array
with this scaling and the prescribed reduction.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitFormalTeich
local notation "E" => VariableOrbitUnits.E 301
open VariableR301UnitAction VariableR301UnitObstruction
open VariableR301UnitClosed VariableR301UnitLocalData VariableR301UnitRealLift
open VariableR301UnitRealResidue VariableSplitSymbolTorsionLift VariableSplitFiltrationStep
open VariableR301UnitAnchor VariableR301Boundary VariableR301CubicData VariableR301UnitReal
open VariableR301UnitFormalLift VariableR301UnitFormalDigit
open VariableR301UnitFormalResidual (Grid)
open VariableR301LocalData (Base)
open VariableR301Admissible (z ξ hz hξ)
open VariableR301Centered (Good)
noncomputable section
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 9500
variable {m : ℕ} (hm : Good m)

def ω (a : R) : B := (a.val:B)^43
def k : B := 3^43

theorem reduce (a : R) : red (ω a) = a := by
  rw [ω,map_pow,map_natCast,ZMod.natCast_zmod_val,ZMod.pow_card]

theorem triple : ∀ a : R, ω (3*a) = k * ω a := by decide +kernel

theorem red_k : red k = 3 := by rw [k,map_pow,map_ofNat]; decide

theorem W_step (i : S) (a : R) : b s (W i a) = W i (3*a) := by
  rw [W,W_action,show sign7 s.1 = 1 by decide,show (s.2:R) = 3 by rfl,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,one_mul]

variable {K : Type*} [Field K] {ι : E →+* K} (h : Base m ι)

structure Lifted (h : Base m ι) (F : Grid) : Prop where
  symm : Symmetric F
  digits : ∀ i a, red (F i a) = real (torsion h) i a
  step : ∀ i a, F i (3*a) = k * F i a

def canonical (i : S) (a : R) := ω (real (torsion h) i a)

theorem lifted (wt : ∀ x : E, x ≠ 0 → h.R (ι (b s x)) = 3 * h.R (ι x)) :
    Lifted h (canonical h) := by
  classical
  refine ⟨fun i a => congrArg ω (symmetric (additive h) i a),fun _ _ => reduce _,?_⟩
  have scale (x : E) : torsion h (b s x) = 3 * torsion h x := by
    by_cases n : x = 0
    · rw [n,map_zero,(additive h).1,mul_zero]
    rw [torsion,ite_eq_right ((map_ne_zero_iff _ (b s).injective).mpr n),torsion,
      ite_eq_right n,wt _ n]
  intro i a
  have e : real (torsion h) i (3*a) = 3 * real (torsion h) i a := by
    rw [real,real,←W_step,show 1-b s (W i a) = b s (1-W i a) by rw [map_sub,map_one],scale]
    ring
  rw [canonical,canonical,e,triple]

#print axioms triple
#print axioms lifted
end
end Proofs.Beal.VariableR301UnitFormalTeich
