module

public import Proofs.Beal.VariableR301UnitTorsion
public import Proofs.Beal.VariableR301UnitEdge
import Mathlib.Tactic

/-! # The mixed determinant of a pair of real coordinates

Summing over inversion of the seventh root removes the even-even and
odd-odd products. The result is twice the normalized mixed determinant.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitProject
open VariableR301UnitAction VariableR301UnitReal
open VariableR301UnitAnchor VariableSplitSymbolCoordinate VariableR301Boundary VariableR301CubicData
open VariableR301UnitAtoms VariableR301UnitObstruction VariableR301UnitTorsion
open VariableR301UnitEdge
local notation "E" => VariableOrbitUnits.E 301
noncomputable section
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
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

theorem project (m : ℕ) (F G : Plane) (x y : Atom) :
    ∑ d : Δ, rate m d * elementary F G d x y = 2 * mixed m (P F G) x y := by
  rw [Fintype.sum_prod_type_right,mixed,orient,orient,orbit,orbit,←Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  let u : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hu : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1,u} := by decide
  rw [hu,Finset.sum_insert (by decide : (1:Multiplicative (ZMod 2)) ∉ ({u}:Finset _)),
    Finset.sum_singleton]
  simp only [rate,show sign (1,t) = 1 from rfl,show sign (u,t) = -1 from rfl,elementary,pull,
    show sign7 1 = 1 by decide,show sign7 u = -1 by decide,one_mul,neg_one_mul,
    P,even,odd]
  have : (2:R) ≠ 0 := by decide
  field_simp
  ring

theorem decompose (F G : Plane) (r : Row) (d : Δ) :
    clean F G r d = triangle (elementary F G d) r := by
  obtain ⟨i,j,l,c⟩ := r
  simp only [clean,det,VariableR301UnitAtoms.U,V,triangle,elementary]
  ring

theorem row (m : ℕ) (F G : Plane) (r : Row) :
    ∑ d : Δ, rate m d * clean F G r d = 2 * triangle (mixed m (P F G)) r := by
  obtain ⟨i,j,l,c⟩ := r
  simp only [decompose,triangle,mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,project]

include h k in
theorem full {m : ℕ} (hm : VariableR301Centered.Good m) (r : Row) (hr : good r) :
    ∑ d : Δ, rate m d * raw φ ψ r d =
      2 * triangle (mixed m (P (real φ) (real ψ))) r := by
  rw [remove h k hm r hr,row]

#print axioms parity
#print axioms project
#print axioms full
end
end Proofs.Beal.VariableR301UnitProject
