module

public import Proofs.Beal.VariableSplitUnitTorsion
import Mathlib.Tactic

/-! # The mixed determinant of a pair of real coordinates

Summing over inversion of the seventh root removes the even-even and
odd-odd products. The result is twice the normalized mixed determinant.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitProject
open VariableR203OrbitUnits VariableSplitUnitAction VariableSplitUnitReal
open VariableSplitUnitAnchor VariableSplitSymbolCoordinate VariableSplitSingleBoundary
open VariableSplitUnitAtoms VariableSplitUnitObstruction VariableSplitUnitTorsion
open VariableSplitUnitEdge
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxHeartbeats 2000000

def odd (F : Plane) (i : S) (a : R) := (F i a - F (-i) a) / 2
def even (F : Plane) (i : S) (a : R) := (F i a + F (-i) a) / 2
def P (F G : Plane) : Mixed := fun i a j b =>
  odd F i a * even G j b - odd G i a * even F j b

variable {φ ψ : E → R} (h : Functional φ) (k : Functional ψ)

include h in
theorem flip (i : S) (a : R) : real φ i (-a) = real φ (-i) a := by
  simpa only [neg_neg] using symmetric h (-i) a

include h k in
theorem parity : Parity (P (real φ) (real ψ)) where
  first := by intros; simp only [P,odd,neg_neg]; ring
  left := by intros; simp only [P,odd,flip h,flip k,neg_neg]; ring
  second := by intros; simp only [P,even,neg_neg]; ring
  right := by intros; simp only [P,even,flip h,flip k,neg_neg]; ring

def elementary (F G : Plane) (d : Δ) (x y : Atom) :=
  pull F d x * pull G d y - pull F d y * pull G d x

theorem project (F G : Plane) (x y : Atom) :
    ∑ d : Δ, rate d * elementary F G d x y = 2 * mixed (P F G) x y := by
  rw [Fintype.sum_prod_type_right,mixed,orient,orient,orbit,orbit,←Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  let m : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have u : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1,m} := by decide
  rw [u,Finset.sum_insert (by decide : (1:Multiplicative (ZMod 2)) ∉ ({m}:Finset _)),
    Finset.sum_singleton]
  simp only [rate,show sign (1,t) = 1 from rfl,show sign (m,t) = -1 from rfl,elementary,pull,
    show sign7 1 = 1 by decide,show sign7 m = -1 by decide,one_mul,neg_one_mul,
    P,even,odd]
  have : (2:R) ≠ 0 := by decide
  field_simp
  ring

theorem decompose (F G : Plane) (r : Row) (d : Δ) :
    clean F G r d = triangle (elementary F G d) r := by
  obtain ⟨i,j,m,c⟩ := r
  simp only [clean,det,VariableSplitUnitAtoms.U,V,triangle,elementary]
  ring

theorem row (F G : Plane) (r : Row) :
    ∑ d : Δ, rate d * clean F G r d = 2 * triangle (mixed (P F G)) r := by
  obtain ⟨i,j,m,c⟩ := r
  simp only [decompose,triangle,mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,project]

include h k in
theorem full (r : Row) (hr : good r) :
    ∑ d : Δ, rate d * raw φ ψ r d =
      2 * triangle (mixed (P (real φ) (real ψ))) r := by
  rw [remove h k r hr,row]

#print axioms parity
#print axioms project
#print axioms full
end
end Proofs.Beal.VariableSplitUnitProject
