module

public import Proofs.Beal.VariableR301PlaceRowLog
public import Proofs.Beal.VariableR301PlaceTableTerms
public import Proofs.Beal.VariableR301UnitObstruction
import Mathlib.Tactic

/-! # The 390 signed evaluations at each weight represent actual local characters -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceMatch
open VariableR301PlaceBase VariableR301PlacePrime VariableR301PlaceEvalRows
open VariableR301UnitObstruction VariableR301CubicData VariableR301UnitAction
open VariableR301Centered (Good)
open VariableR301PlaceTable (Z)
open scoped VariableR301GlobalField
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 7800

abbrev Values := ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
variable (m : ℕ) (hm : Good m)

def Matches (x : K) (u : ℕ × ℕ × ℕ) : Prop :=
  (h m hm).D x = (u.1:Z) ∧ (h m hm).L x = (u.2.1:Z) ∧ (h m hm).L (1-x) = (u.2.2:Z)

def Valid (t : Values) : Prop :=
  ∀ (n : Index m) (e : ℕ) (d : Δ), (e=1 ∧ d=1 ∨ e=6 ∧ d=jIndex) →
    let r := (rows m).get n
    Matches m hm (ι (b d (A m n))) (t e r.1 r.2.1 r.2.2.1)

include hm in
theorem short : ∀ r ∈ rows m, r.2.2.1 ≤ 14 := by
  rcases hm with rfl|rfl <;> decide +kernel

theorem valid : Valid m hm (f m) := by
  intro n e d hd
  let r := (rows m).get n
  have hi : ¬7∣r.1 := (valid_row hm n).1
  have hi' : ¬7∣e*r.1 := by
    intro he
    rcases (show Nat.Prime 7 by decide).dvd_mul.mp he with he|he
    · rcases hd with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> revert he <;> decide
    · exact hi he
  have hn : r.2.2.1+1 < 16 := by
    have : r.2.2.1 ≤ 14 := short m hm _ (List.get_mem _ _)
    omega
  change Matches m hm (ι (b d (VariableR301UnitTarget.A r.1 r.2.1 r.2.2.1)))
    (f m e r.1 r.2.1 r.2.2.1)
  rw [VariableR301PlacePairs.translate _ _ _ _ _ hd]
  obtain ⟨hx,hy⟩ := VariableR301PlacePairs.units _ (e*r.2.1) r.2.2.1 hi'
  exact VariableR301PlaceTableTerms.terms m hm
    (VariableR301PlacePairs.left m hm _ _ _ hi') (VariableR301PlacePairs.right m hm _ _ _)
    (VariableR301PlacePairs.pair m hm _ _ _ hi') hx hy
    (VariableR301PlaceRowLog.left m hm _ _ _ hi' hn) (VariableR301PlaceRowLog.right m hm _ _ _ hn)

#print axioms short
#print axioms valid
end
end Proofs.Beal.VariableR301PlaceMatch
