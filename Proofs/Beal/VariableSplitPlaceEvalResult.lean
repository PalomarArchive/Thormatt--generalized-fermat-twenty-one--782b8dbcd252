module

public import Proofs.Beal.VariableSplitPlaceEvalRows
public import Proofs.Beal.VariableSplitPlaceGridBase
import Mathlib.Tactic

/-! # Signed residue of the 130 conductor 203 rows

Each block is checked by kernel reduction. The short chain of additions
then gives the nonzero residue 406 = 14 · 29 modulo 841.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceEvalResult
open VariableSplitPlaceEvalRows VariableSplitPlaceGridBase VariableSplitSingleBoundary
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

private def block (i : ℕ) := (((rows.drop (10*i)).take 10).map (row f)).sum % 841
private def rest (i : ℕ) := ((rows.drop (10*i)).map (row f)).sum % 841

private theorem next (i : ℕ) : rest i = (block i + rest (i+1)) % 841 := by
  rw [rest,block,rest,←Nat.add_mod,show 10*(i+1)=10*i+10 by omega,
    ←List.drop_drop,←List.sum_append,←List.map_append,List.take_append_drop]

private theorem b0 : block 0 = 464 := by decide +kernel
private theorem b1 : block 1 = 406 := by decide +kernel
private theorem b2 : block 2 = 812 := by decide +kernel
private theorem b3 : block 3 = 261 := by decide +kernel
private theorem b4 : block 4 = 29 := by decide +kernel
private theorem b5 : block 5 = 754 := by decide +kernel
private theorem b6 : block 6 = 58 := by decide +kernel
private theorem b7 : block 7 = 754 := by decide +kernel
private theorem b8 : block 8 = 464 := by decide +kernel
private theorem b9 : block 9 = 609 := by decide +kernel
private theorem b10 : block 10 = 116 := by decide +kernel
private theorem b11 : block 11 = 696 := by decide +kernel
private theorem b12 : block 12 = 29 := by decide +kernel

private theorem last : rest 13=0 := by decide +kernel

private theorem chain {i x y : ℕ} (ha : block i=x) (hb : rest (i+1)=y) :
    rest i=(x+y)%841 :=
  (next i).trans (congrArg (fun k : ℕ => k%841) (congrArg₂ (· + ·) ha hb))

theorem result : compute f=406 := by
  change rest 0=406
  exact chain b0 (chain b1 (chain b2 (chain b3 (chain b4 (chain b5 (chain b6 (chain b7 (chain b8 (chain b9 (chain b10 (chain b11 (chain b12 last))))))))))))

theorem check : compute f≠0 := by rw [result];decide

#print axioms result
#print axioms check
end Proofs.Beal.VariableSplitPlaceEvalResult
