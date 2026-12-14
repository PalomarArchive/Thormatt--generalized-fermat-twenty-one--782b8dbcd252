module

public import Proofs.Beal.VariableR301PlaceGrid
public import Proofs.Beal.VariableR301UnitFormalBase
public import Proofs.Beal.VariableR301PlaceEvalSeven
public import Proofs.Beal.VariableR301PlaceEvalNine
import Mathlib.Tactic

/-! # Natural-number formulas for the two real lifts in each row

The index e is either 1 or 6 and multiplies only the seventh-root
exponent. Compute differences with a nonnegative integer representative
regardless of the size of the input integers.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceGridRow
open VariableR301PlaceBase VariableR301PlaceGrid VariableR301UnitFormalTeich
  VariableR301UnitAnchor VariableR301UnitObstruction
  VariableR301CubicData VariableR301UnitFormalResidual
open VariableR301PlaceGridBase VariableR301UnitFormalBase
  VariableR301UnitFormalScale VariableR301UnitFormalOrbit
open VariableR301PlaceTable (Z)
open VariableR301UnitAction (Δ sign7 jIndex)
open VariableR301PlaceEvalRows (f)
open VariableR301Centered (Good)
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

variable (m : ℕ) (hm : Good m)
section
variable {e : ℕ} {d : Δ} (hd : e=1 ∧ d=1 ∨ e=6 ∧ d=jIndex)
include hd

theorem atom (i a : ℕ) : pull (canonical (h m hm)) d (i,a) = (grid (e*i) a:Z) := by
  have u : sign7 d.1 = (e:S) ∧ (d.2:R) = 1 := by
    rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  change canonical (h m hm) (sign7 d.1 * i) ((d.2:R) * a) = _
  rw [u.1,u.2,one_mul,←Nat.cast_mul,VariableR301PlaceGrid.read]

theorem left (n : Index m) :
    first (canonical (h m hm)) (d,n) =
      (one e ((rows m).get n).1 ((rows m).get n).2.1 ((rows m).get n).2.2.1:Z) := by
  rw [first]
  generalize (rows m).get n = r
  obtain ⟨i,j,r,u⟩ := r
  exact (show pull (canonical (h m hm)) d (i,1) -
    (pull (canonical (h m hm)) d (2*(i+j),2*(r+1))-pull (canonical (h m hm)) d (i+j,r+1)) =
      (one e i j r:Z) by rw [one,diff_cast,diff_cast,atom m hm hd,atom m hm hd,atom m hm hd])

theorem right (n : Index m) :
    second (canonical (h m hm)) (d,n) =
      (two e ((rows m).get n).1 ((rows m).get n).2.1 ((rows m).get n).2.2.1:Z) := by
  rw [second]
  generalize (rows m).get n = r
  obtain ⟨i,j,r,u⟩ := r
  exact (show pull (canonical (h m hm)) d (2*j,2*r) - pull (canonical (h m hm)) d (j,r) -
    (pull (canonical (h m hm)) d (2*(i+j),2*(r+1))-pull (canonical (h m hm)) d (i+j,r+1)) =
      (two e i j r:Z) by rw [two,diff_cast,diff_cast,diff_cast,atom m hm hd,atom m hm hd,atom m hm hd,atom m hm hd])

end

theorem single (n : Index m) {e : ℕ} {d : Δ} (hd : e=1 ∧ d=1 ∨ e=6 ∧ d=jIndex) :
    term (h m hm) (canonical (h m hm)) (d,n) = (entry (f m) e ((rows m).get n) : Z) := by
  obtain ⟨a,b,c⟩ := VariableR301PlaceMatch.valid m hm n e d hd
  rw [term,VariableR301UnitClosed.arg,a,b,c,left m hm hd,right m hm hd,
    entry,value,diff_cast,diff_cast,Nat.cast_mul,Nat.cast_mul]

theorem correct :
    base (h m hm) (canonical (h m hm)) = (compute m (f m) : Z) := by
  rw [compute,show 1849 = 43^2 from rfl,ZMod.natCast_mod,summation,base]
  apply Finset.sum_congr rfl
  intro n _
  rw [row,Nat.cast_mul,diff_cast,delta,single m hm n (e:=1) (d:=1) (.inl ⟨rfl,rfl⟩),
    single m hm n (e:=6) (d:=jIndex) (.inr ⟨rfl,rfl⟩)]

theorem nonzero : base (h m hm) (canonical (h m hm)) ≠ 0 := by
  rw [correct]
  rcases hm with rfl|rfl
  · rw [VariableR301PlaceEvalSeven.result]; decide
  · rw [VariableR301PlaceEvalNine.result]; decide

#print axioms left
#print axioms right
#print axioms correct
#print axioms nonzero
end Proofs.Beal.VariableR301PlaceGridRow
