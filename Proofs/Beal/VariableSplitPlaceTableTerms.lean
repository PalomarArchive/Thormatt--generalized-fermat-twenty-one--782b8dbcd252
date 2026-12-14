module

public import Proofs.Beal.VariableSplitPlaceTableMain
public import Proofs.Beal.VariableSplitPlaceBase
import Mathlib.Tactic

/-! # Applying the finite residue calculation at the chosen prime

A unit pair has no contribution from the valuation determinant.
The core correction and both weight-18 coordinates consequently
use only the two logarithmic derivative tables.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceTableTerms
open VariableSplitPlaceTable VariableSplitPlaceTableMain VariableSplitPlaceTableLog
  VariableSplitPlaceBase VariableSplitPlaceData VariableSplitPlacePrime
  VariableSplitFiltrationTop VariableSplitSymbolJetPlace VariableSplitSymbolJetWedge
  VariableSplitFiltrationLFamily
open VariableSplitSymbolJetSymbol (Entry)
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 6500
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

variable {x : K} {A B : Entry 29 28 75} {s t : Row}

private theorem ram : data.π^(29-1)= -(29:K) := by
  simpa using VariableSplitPlaceLocal.ram

theorem corrected (a : Models data A x) (b : Models data B (1-x))
    (e : A.val+B.val=1) (hx : UnitAt data x) (hy : UnitAt data (1-x))
    {u v : T} (r : Reads A.f u) (q : Reads B.f v) :
    h.D x = D u v := by
  have cv : core 19 (fun i => Lchar data main i x) (fun i => Lchar data main i (1-x)) =
      core 19 (L u) (L v) := by
    rw [core,core]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_Ico.mp hi
    rw [det,det,
      VariableSplitPlaceTableLog.model main ram a r this.1 (by omega),VariableSplitPlaceTableLog.model main ram b q this.1 (by omega),
      VariableSplitPlaceTableLog.model main ram a r (show 2≤19-i by omega) (by omega),
      VariableSplitPlaceTableLog.model main ram b q (show 2≤19-i by omega) (by omega)]
  have z {y : K} (k : UnitAt data y) : VariableSplitSymbolJetFirst.V data y=0 := by
    simp [VariableSplitSymbolJetFirst.V,show data.v y=0 from k]
  change VariableSplitSymbolJetFirst.D data main x=D u v
  rw [VariableSplitSymbolJetFirst.D,VariableSplitFiltrationStep.wedge,z hx,z hy,zero_mul,
    zero_mul,sub_zero,add_zero,VariableSplitPlaceTableRaw.model main ram a b e hx hy r q,
    cv,show VariableSplitSymbolJetFirst.half 29=421 by decide,Nat.cast_ofNat]
  rfl

theorem terms (a : Models data A x) (b : Models data B (1-x))
    (e : A.val+B.val=1) (hx : UnitAt data x) (hy : UnitAt data (1-x))
    (u : Reads A.f (lift s)) (v : Reads B.f (lift t)) :
    h.D x=(values s t).1 ∧ h.L x=(values s t).2.1 ∧ h.L (1-x)=(values s t).2.2 := by
  obtain ⟨d,o,w⟩ := evaluate s t
  exact ⟨(corrected a b e hx hy u v).trans d,
    (primary main low ram a u).trans o,(primary main low ram b v).trans w⟩

#print axioms terms
end
end Proofs.Beal.VariableSplitPlaceTableTerms
