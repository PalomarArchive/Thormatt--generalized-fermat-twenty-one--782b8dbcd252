module

public import Proofs.Beal.VariableR301UnitAnchor
import Mathlib.Tactic

/-! # Reassemble all oriented exterior edges of the unit certificate -/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitEdge
open VariableR301CubicData VariableR301Boundary VariableOrbitBoundaryPack VariableR301UnitAnchor
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

abbrev Edge := Atom → Atom → R

def triangle (w : Edge) (r : Row) :=
  let (i,j,b,_) := r
  let x := (i,1)
  let y := (j,b)
  let y' := (2*j,2*b)
  let z := (i+j,b+1)
  let z' := (2*(i+j),2*(b+1))
  w x y' - w x y + w y' z' - w y' z - w y z' + w y z + w z' x - w z x

variable (m : ℕ) (hm : VariableR301Centered.Good m)

def mixed (F : Mixed) (x y : Atom) := orient m F x y - orient m F y x

variable {F : Mixed} (p : Parity F)
include hm p in
theorem pair (c : ℕ) (x y : Atom) :
    eval (decode m F) (edge m c x y) = (c:R) * mixed m F x y := by
  change eval (decode m F) ([entry m c x y] ++ [entry m (42*c) y x]) = _
  rw [append,normalize m hm p,normalize m hm p,Nat.cast_mul,show ((42:ℕ):R) = -1 by decide,mixed]
  ring

include hm p in
theorem expand (r : Row) :
    eval (decode m F) (terms m r) = (r.2.2.2:R) * triangle (mixed m F) r := by
  obtain ⟨i,j,b,c⟩ := r
  simp only [terms,triangle,append,pair m hm p,Nat.cast_mul,show ((42:ℕ):R) = -1 by decide]
  ring

def line (F : Mixed) (i : S) : R :=
  orbit m F i 1 1 0 + 36 * orbit m F i 1 2 0 + 6 * orbit m F i 1 3 0

theorem column_eq (F : Mixed) (i c : ℕ) :
    eval (decode m F) (column i c) = (c:R) * line m F i := by
  simp only [column,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    read m F i 1 0 (by decide) (by decide),read m F i 2 0 (by decide) (by decide),
    read m F i 3 0 (by decide) (by decide),ZMod.natCast_mod,Nat.cast_mul,
    Nat.cast_one,Nat.cast_zero,line]
  push_cast
  ring

theorem right (F : Mixed) : eval (decode m F) target =
    -(84:R) * (line m F 1 + 36*line m F 2 - 6*line m F 3) := by
  rw [target,append,append,column_eq,column_eq,column_eq,
    show ((29:ℕ):R)=2*36 by decide,show ((31:ℕ):R) = -(2*6) by decide,show -(84:R) = 2 by decide]
  push_cast
  ring

theorem fromList (f : ℕ → R) (l : List Row) :
    eval f (l.flatMap (terms m)) = ∑ i : Fin l.length, eval f (terms m (l.get i)) := by
  have h (t : List Row) :
      eval f (t.flatMap (terms m)) = (t.map fun r => eval f (terms m r)).sum := by
    induction t with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons,append,ih,List.map_cons,List.sum_cons]
  rw [h,←List.sum_ofFn]
  let g := fun r => eval f (terms m r)
  change (l.map g).sum = (List.ofFn (g ∘ l.get)).sum
  rw [←List.map_ofFn,List.ofFn_get]

include hm p in
theorem certificate :
    ∑ i : Fin (rows m).length, (((rows m).get i).2.2.2:R) * triangle (mixed m F) ((rows m).get i) =
       84 * (line m F 1 + 36*line m F 2 - 6*line m F 3) := by
  have h := relation hm (decode m F)
  rw [fromList,right,neg_mul,←sub_eq_add_neg,sub_eq_zero] at h
  simp only [expand m hm p] at h
  exact h

#print axioms expand
#print axioms right
#print axioms certificate
end
end Proofs.Beal.VariableR301UnitEdge
