module

public import Proofs.Beal.VariableSplitPlaceGrid
import Mathlib.Tactic

/-! # Natural-number formulas for the two real lifts in each row

The index e is either 1 or 6 and multiplies only the seventh-root
exponent. Compute differences with a nonnegative integer representative
regardless of the size of the input integers.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceGridRow
open VariableSplitPlaceBase VariableSplitPlaceGrid VariableSplitUnitFormalTeich
  VariableSplitUnitAnchor VariableSplitUnitAction VariableSplitUnitObstruction
  VariableSplitSingleBoundary VariableSplitUnitFormalResidual
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

abbrev Z := ZMod (29^2)

def diff (a b : ℕ) := (a+(841-b%841))%841

theorem diff_cast (a b : ℕ) : (diff a b:Z) = (a:Z)-(b:Z) := by
  rw [diff,show 841 = 29^2 from rfl,ZMod.natCast_mod _ (29^2),Nat.cast_add,
    Nat.cast_sub (Nat.mod_lt b (by decide : 0<29^2)).le,
    ZMod.natCast_mod _ (29^2),show ((29^2:ℕ):Z)=0 from ZMod.natCast_self _]
  ring

def one (e i j m : ℕ) : ℕ :=
  diff (grid (e*i) 1) (diff (grid (e*(2*(i+j))) (2*(m+1))) (grid (e*(i+j)) (m+1)))

def two (e i j m : ℕ) : ℕ :=
  diff (diff (grid (e*(2*j)) (2*m)) (grid (e*j) m))
    (diff (grid (e*(2*(i+j))) (2*(m+1))) (grid (e*(i+j)) (m+1)))

variable {e : ℕ} {d : Δ} (hd : e=1 ∧ d=1 ∨ e=6 ∧ d=jIndex)
include hd

theorem atom (i a : ℕ) : pull (canonical h) d (i,a) = (grid (e*i) a:Z) := by
  have u : sign7 d.1 = (e:S) ∧ (d.2:R) = 1 := by
    rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  change canonical h (sign7 d.1 * i) ((d.2:R) * a) = _
  rw [u.1,u.2,one_mul,←Nat.cast_mul,VariableSplitPlaceGrid.read]

theorem left (n : Index) :
    first (canonical h) (d,n) =
      (one e (rows.get n).1 (rows.get n).2.1 (rows.get n).2.2.1:Z) := by
  rw [first]
  generalize rows.get n = r
  obtain ⟨i,j,m,u⟩ := r
  exact (show pull (canonical h) d (i,1) -
    (pull (canonical h) d (2*(i+j),2*(m+1))-pull (canonical h) d (i+j,m+1)) =
      (one e i j m:Z) by rw [one,diff_cast,diff_cast,atom hd,atom hd,atom hd])

theorem right (n : Index) :
    second (canonical h) (d,n) =
      (two e (rows.get n).1 (rows.get n).2.1 (rows.get n).2.2.1:Z) := by
  rw [second]
  generalize rows.get n = r
  obtain ⟨i,j,m,u⟩ := r
  exact (show pull (canonical h) d (2*j,2*m) - pull (canonical h) d (j,m) -
    (pull (canonical h) d (2*(i+j),2*(m+1))-pull (canonical h) d (i+j,m+1)) =
      (two e i j m:Z) by rw [two,diff_cast,diff_cast,diff_cast,atom hd,atom hd,atom hd,atom hd])

#print axioms left
#print axioms right
end Proofs.Beal.VariableSplitPlaceGridRow
