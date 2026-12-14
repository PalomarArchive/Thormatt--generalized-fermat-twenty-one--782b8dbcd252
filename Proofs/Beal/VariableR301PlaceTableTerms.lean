module

public import Proofs.Beal.VariableR301PlaceTableMain
public import Proofs.Beal.VariableR301PlaceBase
import Mathlib.Tactic

/-! # Applying the finite residue calculation at the chosen prime

A unit pair has no contribution from the valuation determinant.
The core correction and both weight-(m−1) coordinates consequently
use only the two logarithmic derivative tables.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceTableTerms
open VariableR301PlaceTable VariableR301PlaceTableMain VariableR301PlaceTableLog
  VariableR301PlaceBase VariableR301PlaceData VariableR301PlacePrime
  VariableSplitFiltrationTop VariableSplitSymbolJetPlace VariableSplitSymbolJetWedge
  VariableSplitFiltrationLFamily
open VariableSplitSymbolJetSymbol (Entry)
open VariableR301PlaceWindow (main low)
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 6500
open scoped VariableR301GlobalField
variable (m : ℕ) (hm : m=7 ∨ m=9)

variable {x : K} {A B : Entry 43 42 (m+84)} {s t : Row}

private theorem ram : data.π^(43-1)= -(43:K) := by
  simpa using VariableR301PlaceLocal.ram

theorem corrected (a : Models data A x) (b : Models data B (1-x))
    (e : A.val+B.val=1) (hx : UnitAt data x) (hy : UnitAt data (1-x))
    {u v : T} (r : Reads A.f u) (q : Reads B.f v) :
    (h m hm).D x = D m u v := by
  have cv : core m (fun i => Lchar data (main m hm) i x) (fun i => Lchar data (main m hm) i (1-x)) =
      core m (L u) (L v) := by
    rw [core,core]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_Ico.mp hi
    rw [det,det,
      VariableR301PlaceTableLog.model hm (main m hm) ram a r this.1 (by omega),VariableR301PlaceTableLog.model hm (main m hm) ram b q this.1 (by omega),
      VariableR301PlaceTableLog.model hm (main m hm) ram a r (show 2≤m-i by omega) (by omega),
      VariableR301PlaceTableLog.model hm (main m hm) ram b q (show 2≤m-i by omega) (by omega)]
  have z {y : K} (k : UnitAt data y) : VariableSplitSymbolJetFirst.V data y=0 := by
    simp [VariableSplitSymbolJetFirst.V,show data.v y=0 from k]
  change VariableSplitSymbolJetFirst.D data (main m hm) x=D m u v
  rw [VariableSplitSymbolJetFirst.D,VariableSplitFiltrationStep.wedge,z hx,z hy,zero_mul,
    zero_mul,sub_zero,add_zero,VariableR301PlaceTableRaw.model hm (main m hm) ram a b e hx hy r q,
    cv,show VariableSplitSymbolJetFirst.half 43=925 by decide]
  rfl

theorem terms (a : Models data A x) (b : Models data B (1-x))
    (e : A.val+B.val=1) (hx : UnitAt data x) (hy : UnitAt data (1-x))
    (u : Reads A.f (lift s)) (v : Reads B.f (lift t)) :
    (h m hm).D x=(values m s t).1 ∧ (h m hm).L x=(values m s t).2.1 ∧ (h m hm).L (1-x)=(values m s t).2.2 := by
  obtain ⟨d,o,w⟩ := evaluate m s t
  exact ⟨(corrected m hm a b e hx hy u v).trans d,
    (primary hm (main m hm) (low m hm) ram a u).trans o,(primary hm (main m hm) (low m hm) ram b v).trans w⟩

#print axioms terms
end
end Proofs.Beal.VariableR301PlaceTableTerms
