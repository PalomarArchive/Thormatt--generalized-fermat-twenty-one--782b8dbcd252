module

public import Proofs.Beal.VariableSplitPlaceGridRow
import Mathlib.Tactic

/-! # Natural-number evaluation of the base obstruction

Each row takes the difference between the two corrected terms, then
multiplies by the original coefficient. The digit tables supply triples
in the order primitive, first logarithm, second logarithm.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceGridBase
open VariableSplitPlaceBase VariableSplitPlacePrime VariableSplitPlaceGridRow
  VariableSplitUnitFormalBase VariableSplitUnitFormalScale VariableSplitUnitFormalOrbit
  VariableSplitUnitFormalTeich VariableSplitUnitClosed
  VariableSplitUnitAction VariableSplitUnitObstruction VariableSplitSingleBoundary
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

abbrev Values := ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ

def Matches (x : K) (u : ℕ × ℕ × ℕ) : Prop :=
  h.D x = (u.1:Z) ∧ h.L x = (u.2.1:Z) ∧ h.L (1-x) = (u.2.2:Z)

def Valid (f : Values) : Prop :=
  ∀ (n : Index) (e : ℕ) (d : Δ), (e=1 ∧ d=1 ∨ e=6 ∧ d=jIndex) →
    let r := rows.get n
    Matches (arg ι (d,n)) (f e r.1 r.2.1 r.2.2.1)

def value (u : ℕ × ℕ × ℕ) (e i j m : ℕ) : ℕ :=
  diff u.1 (diff (u.2.1 * two e i j m) (u.2.2 * one e i j m))

def entry (f : Values) (e : ℕ) (r : Row) :=
  value (f e r.1 r.2.1 r.2.2.1) e r.1 r.2.1 r.2.2.1

def row (f : Values) (r : Row) :=
  r.2.2.2 * diff (entry f 1 r) (entry f 6 r)

def compute (f : Values) : ℕ := (rows.map (row f)).sum % 841

private theorem summation {α : Type} (l : List α) (g : α → ℕ) :
    ((l.map g).sum : Z) = ∑ n : Fin l.length, (g (l.get n) : Z) := by
  have t : (l.map g).sum = ∑ n : Fin l.length, g (l.get n) := by
    rw [←List.sum_ofFn]
    change (l.map g).sum = (List.ofFn (g ∘ l.get)).sum
    rw [←List.map_ofFn,List.ofFn_get]
  rw [t,Nat.cast_sum]

theorem single (f : Values) (v : Valid f) (n : Index) {e : ℕ} {d : Δ}
    (hd : e=1 ∧ d=1 ∨ e=6 ∧ d=jIndex) :
    term h (canonical h) (d,n) = (entry f e (rows.get n) : Z) := by
  obtain ⟨a,b,c⟩ := v n e d hd
  rw [term,a,b,c,VariableSplitPlaceGridRow.left hd,VariableSplitPlaceGridRow.right hd,
    entry,value,diff_cast,diff_cast,Nat.cast_mul,Nat.cast_mul]

theorem correct (f : Values) (v : Valid f) :
    base h (canonical h) = (compute f : Z) := by
  rw [compute,show 841 = 29^2 from rfl,ZMod.natCast_mod,summation,base]
  apply Finset.sum_congr rfl
  intro n _
  rw [row,Nat.cast_mul,diff_cast,delta,single f v n (e:=1) (d:=1) (.inl ⟨rfl,rfl⟩),
    single f v n (e:=6) (d:=jIndex) (.inr ⟨rfl,rfl⟩)]

theorem nonzero (f : Values) (v : Valid f) (nz : compute f ≠ 0) :
    base h (canonical h) ≠ 0 := by
  rw [correct f v,Ne,ZMod.natCast_eq_zero_iff]
  intro d
  exact (Nat.mod_lt _ (by decide : 0<841)).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) d)

#print axioms correct
#print axioms nonzero
end Proofs.Beal.VariableSplitPlaceGridBase
