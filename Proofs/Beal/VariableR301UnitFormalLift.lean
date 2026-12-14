module

public import Proofs.Beal.VariableR301UnitFormalResidual
import Mathlib.Tactic

/-! # A free change of lift at the first coordinate

Any change of the lifted real torsion coefficients by multiples of
43 contributes a mod-43 exterior pairing. The free unit certificate
applies to arbitrary symmetric arrays, including the quotient of this
difference by 43. If the logarithmic coordinate kills both targets
then the change has zero sum modulo 1849.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitFormalLift
local notation "E" => VariableOrbitUnits.E 301
open VariableR301UnitAction VariableR301UnitObstruction
open VariableR301UnitClosed VariableR301UnitLocalData VariableR301UnitRealResidue
open VariableSplitSymbolTorsionLift VariableSplitSymbolCorrected VariableSplitSymbolComparison
open VariableR301UnitAnchor VariableR301Boundary VariableR301CubicData VariableR301UnitReal
open VariableR301UnitTorsion VariableR301UnitProject VariableR301UnitEdge
open VariableR301UnitOrbit VariableR301UnitWord
open VariableR301UnitFormalResidual (Grid)
open VariableR301LocalData (Base)
open VariableR301Admissible (z ξ hz hξ)
open VariableR301Centered (Good)
noncomputable section
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxHeartbeats 1600000
set_option maxRecDepth 9500
variable {m : ℕ} (hm : Good m)

def Symmetric {M : Type} (F : S → R → M) : Prop := ∀ i j, F (-i) (-j) = F i j

theorem flip_right {F : Plane} (h : Symmetric F) (i : S) (a : R) :
    F i (-a) = F (-i) a := by simpa only [neg_neg] using h (-i) a

theorem parity {F G : Plane} (h : Symmetric F) (k : Symmetric G) : Parity (P F G) where
  first := by intros; simp only [P,odd,neg_neg]; ring
  left := by intros; simp only [P,odd,flip_right h,flip_right k,neg_neg]; ring
  second := by intros; simp only [P,even,neg_neg]; ring
  right := by intros; simp only [P,even,flip_right h,flip_right k,neg_neg]; ring

theorem normalized (m : ℕ) (F G : Plane) (i : Index m) :
    ∑ d : Δ, a m (d,i) * clean F G ((rows m).get i) d =
      (2:R)/84 * ((((rows m).get i).2.2.2:R) * triangle (mixed m (P F G)) ((rows m).get i)) := by
  calc
    _ = (((rows m).get i).2.2.2:R) / 84 * ∑ d : Δ, rate m d * clean F G ((rows m).get i) d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold a rate
      dsimp only
      ring
    _ = _ := by rw [row m F G]; ring

include hm in
theorem free {F G : Plane} (h : Symmetric F) (k : Symmetric G) :
    ∑ v : J m, a m v * clean F G ((rows m).get v.2) v.1 =
      2 * (total m F * side G - side F * total m G) := by
  rw [Fintype.sum_prod_type_right]
  simp only [normalized m F G]
  rw [←Finset.mul_sum,certificate m hm (parity h k),all_lines,←mul_assoc,
    div_mul_cancel₀ _ (by decide : (84:R) ≠ 0)]

theorem quotient {F G : Grid} (hf : Symmetric F) (hg : Symmetric G)
    (eq : ∀ i j, red (F i j) = red (G i j)) :
    ∃ H : Plane, Symmetric H ∧ ∀ i j, F i j - G i j = up (H i j) := by
  choose H h using fun i j => up_of_red
    (show red (F i j - G i j) = 0 by rw [map_sub,eq,sub_self])
  exact ⟨H,fun i j => up_injective (by rw [h,h,hf,hg]),fun i j => (h i j).symm⟩

open VariableR301UnitAtoms (U V pull)
open VariableR301UnitFormalResidual (first second)

theorem difference {F G : Grid} {H : Plane}
    (eq : ∀ i j, F i j - G i j = up (H i j)) (k : J m) :
    first F k - first G k = up (U (pull H k.1) ((rows m).get k.2)) ∧
      second F k - second G k = up (V (pull H k.1) ((rows m).get k.2)) := by
  simp only [first,second,VariableR301UnitFormalResidual.U,VariableR301UnitFormalResidual.V,
    VariableR301UnitFormalResidual.pull,U,V,pull,up_sub,←eq]
  constructor <;> ring

variable {K : Type*} [Field K] {ι : E →+* K} (h : Base m ι)

structure Log (h : Base m ι) (F : Plane) : Prop where
  symm : Symmetric F
  left : ∀ k, red (h.L (arg m ι k)) = U (pull F k.1) ((rows m).get k.2)
  right : ∀ k, red (h.L (1-arg m ι k)) = V (pull F k.1) ((rows m).get k.2)
  zero : total m F = 0
  fixed : side F = 0

include hm in
theorem same {Y : Plane} (l : Log h Y) {F G : Grid}
    (hf : Symmetric F) (hg : Symmetric G) (eq : ∀ i j, red (F i j) = red (G i j)) :
    VariableR301UnitFormalResidual.residual h F = VariableR301UnitFormalResidual.residual h G := by
  obtain ⟨H,k,he⟩ := quotient hf hg eq
  have v := free hm k l.symm
  rw [l.zero,l.fixed,mul_zero,mul_zero,sub_zero,mul_zero] at v
  rw [←sub_eq_zero,VariableR301UnitFormalResidual.residual,
    VariableR301UnitFormalResidual.residual,←Finset.sum_sub_distrib,
    ←up_zero,←v,up_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨e₁,e₂⟩ := difference he t
  rw [clean,det,←l.left,←l.right,←coeff_red,mul_comm (red (coeff m t)),←up_mul,up_sub,
    ←up_mul,←up_mul,←e₁,←e₂]
  ring

#print axioms free
#print axioms same
end
end Proofs.Beal.VariableR301UnitFormalLift
