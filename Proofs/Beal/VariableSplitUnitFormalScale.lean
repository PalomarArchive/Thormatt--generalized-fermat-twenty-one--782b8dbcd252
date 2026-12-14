module

public import Proofs.Beal.VariableSplitUnitFormalTeich
import Mathlib.Tactic

/-! # Scaling and paired first-digit cancellation

The formal residual for a single term has weight 19 at doubled
precision. Its reduction may be nonzero because real coordinates omit
the monomial. The reductions cancel on each simultaneous-inversion
pair, exactly the condition needed before summing lifted row weights.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitFormalScale
open VariableR203OrbitUnits (E)
open VariableSplitUnitAction VariableSplitUnitObstruction
open VariableSplitUnitClosed VariableSplitUnitLocalData VariableSplitUnitRealLift
open VariableSplitUnitRealResidue VariableSplitSymbolTorsionLift VariableSplitFiltrationStep
open VariableSplitUnitAnchor VariableSplitSingleBoundary VariableSplitUnitReal
open VariableSplitUnitFormalDigit VariableSplitUnitFormalTeich
open VariableSplitUnitFormalResidual (Grid first second pull U V)
open VariableSplitUnitTorsion (bar)
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxHeartbeats 1600000
set_option maxRecDepth 9500

def turn (v : J) : J := (s*v.1,v.2)

theorem flip_turn (v : J) : flip (turn v) = turn (flip v) := by
  simp only [VariableSplitUnitLocalData.flip,turn,mul_left_comm bar s]

variable {K : Type*} [Field K] {ι : E →+* K} (h : Base ι)

structure Scale (h : Base ι) : Prop where
  kill : h.L (ι ξ) = 0
  first : ∀ v, h.L (h.w.σ (arg ι v)) = k^18 * h.L (arg ι v)
  second : ∀ v, h.L (h.w.σ (1-arg ι v)) = k^18 * h.L (1-arg ι v)
  main : ∀ v, h.D (h.w.σ (arg ι v)) = k^19 * h.D (arg ι v)

def term (F : Grid) (v : J) :=
  h.D (arg ι v) - (h.L (arg ι v) * second F v - h.L (1-arg ι v) * first F v)

variable {h} {F : Grid} (r : Lifted h F)

include r in
theorem pull_turn (d : Δ) (x : Atom) : pull F (s*d) x = k * pull F d x := by
  simp only [pull,Prod.fst_mul,Prod.snd_mul,VariableSplitUnitAction.sign_mul,
    show sign7 s.1 = 1 by decide,one_mul,Units.val_mul,show (s.2:R)=2 by rfl,
    mul_assoc,r.step]

include r in
theorem scale (w : Scale h) (v : J) : term h F (turn v) = k^19 * term h F v := by
  have l : first F (turn v) = k * first F v := by
    simp only [first,U,turn,pull_turn r,mul_sub]
  have m : second F (turn v) = k * second F v := by
    simp only [second,V,turn,pull_turn r,mul_sub]
  have e : arg ι (turn v) = h.w.σ (arg ι v) := by
    simp only [arg,turn,map_mul,AlgEquiv.mul_apply,h.ext]
  rw [term,term,l,m,e,w.first,show 1-h.w.σ (arg ι v) = h.w.σ (1-arg ι v) by
    rw [map_sub,map_one],w.second,w.main]
  ring

include r in
theorem reduce_first (v : J) :
    red (first F v) = h.R (arg ι v) + (v.1.2:R)*(rows.get v.2).2.2.1/2 := by
  have e : red (first F v) =
      VariableSplitUnitAtoms.U (VariableSplitUnitAtoms.pull (real (torsion h)) v.1)
        (rows.get v.2) := by
    simp only [first,U,pull,map_sub,r.digits,VariableSplitUnitAtoms.U,VariableSplitUnitAtoms.pull]
  obtain ⟨hi,_,hij,_⟩ := valid_row v.2
  have u := VariableSplitUnitAtoms.first (additive h) v.1 _ _ (rows.get v.2).2.2.1
    (rows.get v.2).2.2.2 hi hij
  rw [torsion_ξ,mul_one] at u
  have eq : torsion h (X v) = h.R (arg ι v) := by
    classical
    rw [torsion,ite_eq_right (X_ne v)];rfl
  rw [e,←eq,X,A,u,sub_add_cancel]

include r in
theorem reduce_second (v : J) :
    red (second F v) = h.R (1-arg ι v) - (v.1.2:R)/2 := by
  have e : red (second F v) =
      VariableSplitUnitAtoms.V (VariableSplitUnitAtoms.pull (real (torsion h)) v.1)
        (rows.get v.2) := by
    simp only [second,V,pull,map_sub,r.digits,VariableSplitUnitAtoms.V,VariableSplitUnitAtoms.pull]
  obtain ⟨_,hj,hij,_⟩ := valid_row v.2
  have u := VariableSplitUnitAtoms.second (additive h) v.1 _ _ (rows.get v.2).2.2.1
    (rows.get v.2).2.2.2 hj hij
  rw [torsion_ξ,mul_one,map_sub,map_one] at u
  have eq : torsion h (1-X v) = h.R (1-arg ι v) := by
    classical
    rw [torsion,ite_eq_right (Y_ne v),map_sub,map_one];rfl
  rw [e,←eq,X,A,u,add_sub_cancel_right]

include r in
theorem reduced (v : J) :
    red (term h F v) = (v.1.2:R) *
      (red (h.L (arg ι v)) + (rows.get v.2).2.2.1 * red (h.L (1-arg ι v))) / 2 := by
  have x : arg ι v ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr (X_ne v)
  have y : 1-arg ι v ≠ 0 := by
    rw [show 1-arg ι v = ι (1-X v) by rw [map_sub,map_one];rfl]
    exact (map_ne_zero_iff ι ι.injective).mpr (Y_ne v)
  rw [term,map_sub,h.first x y,map_sub,map_mul,map_mul,reduce_first r,reduce_second r]
  ring

include r in
theorem paired (w : Scale h) (v : J) : red (term h F v + term h F (flip v)) = 0 := by
  have lin : Character (h.L ∘ ι) := fun {x y} nx ny => by
    simp only [Function.comp_apply,map_mul]
    exact h.linear ((map_ne_zero_iff ι ι.injective).mpr nx)
      ((map_ne_zero_iff ι ι.injective).mpr ny)
  obtain ⟨l,m⟩ := stable lin w.kill v
  simp only [Function.comp_apply,map_sub,map_one] at l m
  have la : h.L (arg ι (flip v)) = h.L (arg ι v) := l
  have lb : h.L (1-arg ι (flip v)) = h.L (1-arg ι v) := m
  rw [map_add,reduced r,reduced r,la,lb]
  simp only [VariableSplitUnitLocalData.flip,Prod.snd_mul,Units.val_mul,show (bar.2:R)=-1 by rfl]
  ring

#print axioms scale
#print axioms reduced
#print axioms paired
end
end Proofs.Beal.VariableSplitUnitFormalScale
