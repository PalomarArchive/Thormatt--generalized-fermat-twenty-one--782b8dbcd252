module

public import Proofs.Beal.VariableR301UnitFormalTeich
import Mathlib.Tactic

/-! # Scaling and paired first-digit cancellation

The formal residual for a single term has weight m at doubled
precision. Its reduction may be nonzero because real coordinates omit
the monomial. The reductions cancel on each simultaneous-inversion
pair, exactly the condition needed before summing lifted row weights.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitFormalScale
local notation "E" => VariableOrbitUnits.E 301
open VariableR301UnitAction VariableR301UnitObstruction
open VariableR301UnitClosed VariableR301UnitLocalData VariableR301UnitRealLift
open VariableR301UnitRealResidue VariableSplitSymbolTorsionLift VariableSplitFiltrationStep
open VariableR301UnitAnchor VariableR301Boundary VariableR301CubicData VariableR301UnitReal
open VariableR301UnitFormalDigit VariableR301UnitFormalTeich
open VariableR301UnitFormalResidual (Grid first second pull U V)
open VariableR301UnitTorsion (bar)
open VariableR301LocalData (Base)
open VariableR301Admissible (z ξ hz hξ)
open VariableR301Centered (Good)
noncomputable section
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxHeartbeats 1600000
set_option maxRecDepth 9500
variable {m : ℕ} (hm : Good m)

def turn (v : J m) : J m := (s*v.1,v.2)

theorem flip_turn (v : J m) : flip (turn v) = turn (flip v) := by
  simp only [VariableR301UnitLocalData.flip,turn,mul_left_comm bar s]

variable {K : Type*} [Field K] {ι : E →+* K} (h : Base m ι)

structure Scale (h : Base m ι) : Prop where
  kill : h.L (ι ξ) = 0
  first : ∀ v, h.L (h.w.σ (arg m ι v)) = k^(m-1) * h.L (arg m ι v)
  second : ∀ v, h.L (h.w.σ (1-arg m ι v)) = k^(m-1) * h.L (1-arg m ι v)
  main : ∀ v, h.D (h.w.σ (arg m ι v)) = k^m * h.D (arg m ι v)

def term (F : Grid) (v : J m) :=
  h.D (arg m ι v) - (h.L (arg m ι v) * second F v - h.L (1-arg m ι v) * first F v)

variable {h} {F : Grid} (r : Lifted h F)

include r in
theorem pull_turn (d : Δ) (x : Atom) : pull F (s*d) x = k * pull F d x := by
  simp only [pull,Prod.fst_mul,Prod.snd_mul,VariableR301UnitAction.sign_mul,
    show sign7 s.1 = 1 by decide,one_mul,Units.val_mul,show (s.2:R)=3 by rfl,
    mul_assoc,r.step]

include r hm in
theorem scale (w : Scale h) (v : J m) : term h F (turn v) = k^m * term h F v := by
  have l : first F (turn v) = k * first F v := by
    simp only [first,U,turn,pull_turn r,mul_sub]
  have m' : second F (turn v) = k * second F v := by
    simp only [second,V,turn,pull_turn r,mul_sub]
  have e : arg m ι (turn v) = h.w.σ (arg m ι v) := by
    simp only [arg,turn,map_mul,AlgEquiv.mul_apply,h.ext]
  rw [term,term,l,m',e,w.first,show 1-h.w.σ (arg m ι v) = h.w.σ (1-arg m ι v) by
    rw [map_sub,map_one],w.second,w.main]
  have pow : k^m = k^(m-1)*k := by rw [←pow_succ,Nat.sub_add_cancel (by rcases hm with rfl|rfl <;> decide : 1 ≤ m)]
  rw [pow]
  ring

include r hm in
theorem reduce_first (v : J m) :
    red (first F v) = h.R (arg m ι v) + (v.1.2:R)*((rows m).get v.2).2.2.1/2 := by
  have e : red (first F v) =
      VariableR301UnitAtoms.U (VariableR301UnitAtoms.pull (real (torsion h)) v.1)
        ((rows m).get v.2) := by
    simp only [first,U,pull,map_sub,r.digits,VariableR301UnitAtoms.U,VariableR301UnitAtoms.pull]
  obtain ⟨hi,_,hij,_⟩ := valid_row hm v.2
  have u := VariableR301UnitAtoms.first (additive h) v.1 _ _ ((rows m).get v.2).2.2.1
    ((rows m).get v.2).2.2.2 hi hij
  rw [torsion_ξ,mul_one] at u
  have eq : torsion h (X v) = h.R (arg m ι v) := by
    classical
    rw [torsion,ite_eq_right (X_ne hm v)];rfl
  rw [e,←eq,X,A,u,sub_add_cancel]

include r hm in
theorem reduce_second (v : J m) :
    red (second F v) = h.R (1-arg m ι v) - (v.1.2:R)/2 := by
  have e : red (second F v) =
      VariableR301UnitAtoms.V (VariableR301UnitAtoms.pull (real (torsion h)) v.1)
        ((rows m).get v.2) := by
    simp only [second,V,pull,map_sub,r.digits,VariableR301UnitAtoms.V,VariableR301UnitAtoms.pull]
  obtain ⟨_,hj,hij,_⟩ := valid_row hm v.2
  have u := VariableR301UnitAtoms.second (additive h) v.1 _ _ ((rows m).get v.2).2.2.1
    ((rows m).get v.2).2.2.2 hj hij
  rw [torsion_ξ,mul_one,map_sub,map_one] at u
  have eq : torsion h (1-X v) = h.R (1-arg m ι v) := by
    classical
    rw [torsion,ite_eq_right (Y_ne hm v),map_sub,map_one];rfl
  rw [e,←eq,X,A,u,add_sub_cancel_right]

include r hm in
theorem reduced (v : J m) :
    red (term h F v) = (v.1.2:R) *
      (red (h.L (arg m ι v)) + ((rows m).get v.2).2.2.1 * red (h.L (1-arg m ι v))) / 2 := by
  have x : arg m ι v ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr (X_ne hm v)
  have y : 1-arg m ι v ≠ 0 := by
    rw [show 1-arg m ι v = ι (1-X v) by rw [map_sub,map_one];rfl]
    exact (map_ne_zero_iff ι ι.injective).mpr (Y_ne hm v)
  rw [term,map_sub,h.first x y,map_sub,map_mul,map_mul,reduce_first hm r,reduce_second hm r]
  ring

include r hm in
theorem paired (w : Scale h) (v : J m) : red (term h F v + term h F (flip v)) = 0 := by
  have lin : Character (h.L ∘ ι) := fun {x y} nx ny => by
    simp only [Function.comp_apply,map_mul]
    exact h.linear ((map_ne_zero_iff ι ι.injective).mpr nx)
      ((map_ne_zero_iff ι ι.injective).mpr ny)
  obtain ⟨l,m'⟩ := stable hm lin w.kill v
  simp only [Function.comp_apply,map_sub,map_one] at l m'
  have la : h.L (arg m ι (flip v)) = h.L (arg m ι v) := l
  have lb : h.L (1-arg m ι (flip v)) = h.L (1-arg m ι v) := m'
  rw [map_add,reduced hm r,reduced hm r,la,lb]
  simp only [VariableR301UnitLocalData.flip,Prod.snd_mul,Units.val_mul,show (bar.2:R)=-1 by rfl]
  ring

#print axioms scale
#print axioms reduced
#print axioms paired
end
end Proofs.Beal.VariableR301UnitFormalScale
