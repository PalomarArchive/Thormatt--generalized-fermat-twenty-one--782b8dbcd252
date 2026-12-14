module

public import Proofs.Beal.VariableSplitUnitFormalResidual
import Mathlib.Tactic

/-! # A free change of lift at the first coordinate

Any change of the lifted real torsion coefficients by multiples of
29 contributes a mod-29 exterior pairing. The free unit certificate
applies to arbitrary symmetric arrays, including the quotient of this
difference by 29. If the logarithmic coordinate kills both targets
then the change has zero sum modulo 841.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitFormalLift
open VariableR203OrbitUnits (E)
open VariableSplitUnitAction VariableSplitUnitObstruction
open VariableSplitUnitClosed VariableSplitUnitLocalData VariableSplitUnitRealResidue
open VariableSplitSymbolTorsionLift VariableSplitSymbolCorrected VariableSplitSymbolComparison
open VariableSplitUnitAnchor VariableSplitSingleBoundary VariableSplitUnitReal
open VariableSplitUnitTorsion VariableSplitUnitProject VariableSplitUnitEdge
open VariableSplitUnitOrbit VariableSplitUnitWord
open VariableSplitUnitFormalResidual (Grid)
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxHeartbeats 1600000
set_option maxRecDepth 9500

def Symmetric {M : Type} (F : S → R → M) : Prop := ∀ i j, F (-i) (-j) = F i j

theorem flip_right {F : Plane} (h : Symmetric F) (i : S) (a : R) :
    F i (-a) = F (-i) a := by simpa only [neg_neg] using h (-i) a

theorem parity {F G : Plane} (h : Symmetric F) (k : Symmetric G) : Parity (P F G) where
  first := by intros; simp only [P,odd,neg_neg]; ring
  left := by intros; simp only [P,odd,flip_right h,flip_right k,neg_neg]; ring
  second := by intros; simp only [P,even,neg_neg]; ring
  right := by intros; simp only [P,even,flip_right h,flip_right k,neg_neg]; ring

theorem normalized (F G : Plane) (i : Index) :
    ∑ d : Δ, a (d,i) * clean F G (rows.get i) d =
      (2:R)/56 * (((rows.get i).2.2.2:R) * triangle (mixed (P F G)) (rows.get i)) := by
  calc
    _ = ((rows.get i).2.2.2:R) / 56 * ∑ d : Δ, rate d * clean F G (rows.get i) d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold a rate
      dsimp only
      ring
    _ = _ := by rw [row F G]; ring

theorem free {F G : Plane} (h : Symmetric F) (k : Symmetric G) :
    ∑ v : J, a v * clean F G (rows.get v.2) v.1 =
      2 * (total F * side G - side F * total G) := by
  rw [Fintype.sum_prod_type_right]
  simp only [normalized F G]
  rw [←Finset.mul_sum,certificate (parity h k),all_lines,←mul_assoc,
    div_mul_cancel₀ _ (by decide : (56:R) ≠ 0)]

theorem quotient {F G : Grid} (hf : Symmetric F) (hg : Symmetric G)
    (eq : ∀ i j, red (F i j) = red (G i j)) :
    ∃ H : Plane, Symmetric H ∧ ∀ i j, F i j - G i j = up (H i j) := by
  choose H h using fun i j => up_of_red
    (show red (F i j - G i j) = 0 by rw [map_sub,eq,sub_self])
  exact ⟨H,fun i j => up_injective (by rw [h,h,hf,hg]),fun i j => (h i j).symm⟩

open VariableSplitUnitAtoms (U V pull)
open VariableSplitUnitFormalResidual (first second)

theorem difference {F G : Grid} {H : Plane}
    (eq : ∀ i j, F i j - G i j = up (H i j)) (k : J) :
    first F k - first G k = up (U (pull H k.1) (rows.get k.2)) ∧
      second F k - second G k = up (V (pull H k.1) (rows.get k.2)) := by
  simp only [first,second,VariableSplitUnitFormalResidual.U,VariableSplitUnitFormalResidual.V,
    VariableSplitUnitFormalResidual.pull,U,V,pull,up_sub,←eq]
  constructor <;> ring

variable {K : Type*} [Field K] {ι : E →+* K} (h : Base ι)

structure Log (h : Base ι) (F : Plane) : Prop where
  symm : Symmetric F
  left : ∀ k, red (h.L (arg ι k)) = U (pull F k.1) (rows.get k.2)
  right : ∀ k, red (h.L (1-arg ι k)) = V (pull F k.1) (rows.get k.2)
  zero : total F = 0
  fixed : side F = 0

theorem same {Y : Plane} (l : Log h Y) {F G : Grid}
    (hf : Symmetric F) (hg : Symmetric G) (eq : ∀ i j, red (F i j) = red (G i j)) :
    VariableSplitUnitFormalResidual.residual h F = VariableSplitUnitFormalResidual.residual h G := by
  obtain ⟨H,k,he⟩ := quotient hf hg eq
  have v := free k l.symm
  rw [l.zero,l.fixed,mul_zero,mul_zero,sub_zero,mul_zero] at v
  rw [←sub_eq_zero,VariableSplitUnitFormalResidual.residual,
    VariableSplitUnitFormalResidual.residual,←Finset.sum_sub_distrib,
    ←up_zero,←v,up_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨e₁,e₂⟩ := difference he t
  rw [clean,det,←l.left,←l.right,←coeff_red,mul_comm (red (coeff t)),←up_mul,up_sub,
    ←up_mul,←up_mul,←e₁,←e₂]
  ring

#print axioms free
#print axioms same
end
end Proofs.Beal.VariableSplitUnitFormalLift
