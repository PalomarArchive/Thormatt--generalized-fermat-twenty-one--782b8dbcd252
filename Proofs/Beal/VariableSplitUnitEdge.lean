module

public import Proofs.Beal.VariableSplitUnitAnchor
import Mathlib.Tactic

/-! # Reassemble all oriented exterior edges of the unit certificate -/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitEdge
open VariableSplitSingleBoundary VariableSplitUnitTable VariableSplitUnitAnchor
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

abbrev Edge := Atom → Atom → R

def triangle (w : Edge) (r : Row) :=
  let (i,j,b,_) := r
  let x := (i,1)
  let y := (j,b)
  let y' := (2*j,2*b)
  let z := (i+j,b+1)
  let z' := (2*(i+j),2*(b+1))
  w x y' - w x y + w y' z' - w y' z - w y z' + w y z + w z' x - w z x

def mixed (F : Mixed) (x y : Atom) := orient F x y - orient F y x

variable {F : Mixed} (p : Parity F)
include p in
theorem pair (c : ℕ) (x y : Atom) :
    eval (decode F) (edge c x y) = (c:R) * mixed F x y := by
  change eval (decode F) ([entry c x y] ++ [entry (28*c) y x]) = _
  rw [append,normalize p,normalize p,Nat.cast_mul,show ((28:ℕ):R) = -1 by decide,mixed]
  ring

include p in
theorem expand (r : Row) :
    eval (decode F) (terms r) = (r.2.2.2:R) * triangle (mixed F) r := by
  obtain ⟨i,j,b,c⟩ := r
  simp only [terms,triangle,append,pair p,Nat.cast_mul,show ((28:ℕ):R) = -1 by decide]
  ring

def line (F : Mixed) (i : S) : R :=
  -6 * orbit F i 1 1 0 + 2 * orbit F i 1 2 0 + 4 * orbit F i 1 3 0

theorem column_eq (F : Mixed) (i c : ℕ) :
    eval (decode F) (column i c) = (c:R) * line F i := by
  simp only [column,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    read F i 1 0 (by decide) (by decide),read F i 2 0 (by decide) (by decide),
    read F i 3 0 (by decide) (by decide),ZMod.natCast_mod,Nat.cast_mul,
    Nat.cast_one,Nat.cast_zero,show ((23:ℕ):R) = -6 by decide,line]
  push_cast
  ring

theorem right (F : Mixed) : eval (decode F) target =
    -(56:R) * (line F 1 + line F 2 - line F 3) := by
  rw [target,append,append,column_eq,column_eq,column_eq,
    show ((27:ℕ):R) = -2 by decide,show -(56:R) = 2 by decide]
  push_cast
  ring

theorem fromList (f : ℕ → R) (l : List Row) :
    eval f (l.flatMap terms) = ∑ i : Fin l.length, eval f (terms (l.get i)) := by
  have h (t : List Row) :
      eval f (t.flatMap terms) = (t.map fun r => eval f (terms r)).sum := by
    induction t with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons,append,ih,List.map_cons,List.sum_cons]
  rw [h,←List.sum_ofFn]
  let g := fun r => eval f (terms r)
  change (l.map g).sum = (List.ofFn (g ∘ l.get)).sum
  rw [←List.map_ofFn,List.ofFn_get]

include p in
theorem certificate :
    ∑ i : Fin rows.length, ((rows.get i).2.2.2:R) * triangle (mixed F) (rows.get i) =
       56 * (line F 1 + line F 2 - line F 3) := by
  have h := relation (decode F)
  rw [fromList,right,neg_mul,←sub_eq_add_neg,sub_eq_zero] at h
  simp only [expand p] at h
  exact h

#print axioms expand
#print axioms right
#print axioms certificate
end
end Proofs.Beal.VariableSplitUnitEdge
