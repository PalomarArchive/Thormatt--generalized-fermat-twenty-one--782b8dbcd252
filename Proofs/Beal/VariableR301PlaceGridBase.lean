module

public import Proofs.Beal.VariableR301PlaceMatch
import Mathlib.Tactic

/-! # Signed arithmetic of the 195 rows at the completion over four

The grid is a Teichmüller lift of the first logarithmic coefficient
after subtracting half of the root exponent. Each signed term subtracts
the alternating product of the two logarithms with these lifts.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceGridBase
open VariableR301CubicData VariableR301PlaceMatch VariableR301PlaceEvalRows
open VariableR301PlaceTable (Z)
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

def slope (i : ℕ) := ([0,8,2,7,36,41,35] : List ℕ)[i%7]?.getD 0

def grid (i a : ℕ) : ℕ := ((slope i * a)%43)^43 % 1849

def diff (a b : ℕ) := (a+(1849-b%1849))%1849

theorem diff_cast (a b : ℕ) : (diff a b:Z) = (a:Z)-(b:Z) := by
  rw [diff,show 1849 = 43^2 from rfl,ZMod.natCast_mod _ (43^2),Nat.cast_add,
    Nat.cast_sub (Nat.mod_lt b (by decide : 0<43^2)).le,
    ZMod.natCast_mod _ (43^2),show ((43^2:ℕ):Z)=0 from ZMod.natCast_self _]
  ring

def one (e i j n : ℕ) : ℕ :=
  diff (grid (e*i) 1) (diff (grid (e*(2*(i+j))) (2*(n+1))) (grid (e*(i+j)) (n+1)))

def two (e i j n : ℕ) : ℕ :=
  diff (diff (grid (e*(2*j)) (2*n)) (grid (e*j) n))
    (diff (grid (e*(2*(i+j))) (2*(n+1))) (grid (e*(i+j)) (n+1)))

def value (u : ℕ × ℕ × ℕ) (e i j n : ℕ) : ℕ :=
  diff u.1 (diff (u.2.1 * two e i j n) (u.2.2 * one e i j n))

def entry (v : Values) (e : ℕ) (r : Row) :=
  value (v e r.1 r.2.1 r.2.2.1) e r.1 r.2.1 r.2.2.1

def row (v : Values) (r : Row) :=
  r.2.2.2 * diff (entry v 1 r) (entry v 6 r)

def compute (m : ℕ) (v : Values) : ℕ := ((rows m).map (row v)).sum % 1849

theorem summation {α : Type} (l : List α) (g : α → ℕ) :
    ((l.map g).sum : Z) = ∑ n : Fin l.length, (g (l.get n) : Z) := by
  have t : (l.map g).sum = ∑ n : Fin l.length, g (l.get n) := by
    rw [←List.sum_ofFn]
    change (l.map g).sum = (List.ofFn (g ∘ l.get)).sum
    rw [←List.map_ofFn,List.ofFn_get]
  rw [t,Nat.cast_sum]

def block (m i : ℕ) := ((((rows m).drop (3*i)).take 3).map (row (f m))).sum % 1849
def rest (m i : ℕ) := (((rows m).drop (3*i)).map (row (f m))).sum % 1849

theorem next (m i : ℕ) : rest m i = (block m i + rest m (i+1)) % 1849 := by
  rw [rest,block,rest,←Nat.add_mod,show 3*(i+1)=3*i+3 by omega,
    ←List.drop_drop,←List.sum_append,←List.map_append,List.take_append_drop]

theorem chain {m i x y : ℕ} (ha : block m i=x) (hb : rest m (i+1)=y) :
    rest m i=(x+y)%1849 :=
  (next m i).trans (congrArg (fun k : ℕ => k%1849) (congrArg₂ (· + ·) ha hb))

/-- Remove the empty prefix symbolically, before specializing the weight.
This prevents reduction of the entire sum during the final conversion. -/
theorem finish {m x : ℕ} (e : rest m 0 = x) : compute m (f m) = x := by
  simpa only [rest,Nat.mul_zero,List.drop_zero,compute] using e

#print axioms diff_cast
#print axioms chain
end Proofs.Beal.VariableR301PlaceGridBase
