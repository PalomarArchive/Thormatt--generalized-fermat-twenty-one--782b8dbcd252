module

public import Proofs.Beal.VariableR301PlaceDepth
public import Proofs.Beal.VariableR301PlaceLocal
import Mathlib.Tactic

/-! # The deep cutoff from two weighted logarithmic characters -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceCutoff
open VariableR301PlacePrime VariableR301PlaceLocal VariableR301PlaceData
open VariableR301LocalData VariableSplitFiltrationCharacters VariableSplitSymbolJetBound
open scoped VariableR301GlobalField
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

local instance : CharZero K := charZero_of_injective_ringHom ι.injective

theorem cutoff {m N M : ℕ} (hm : m=7 ∨ m=9) (j : Window 43 42 m N)
    (w : Window 43 42 (m-1) M) (h : Base m ι)
    (p : h.P = data) (r : h.R=VariableSplitFiltrationFirst.R data)
    (pr : PrincipalLog h)
    (eL : h.L=VariableSplitFiltrationLCharacter.L data w)
    (eD : h.D=VariableSplitSymbolJetFirst.D data j) : h.Small Ω := by
  intro ρ lift g act f model
  rw [p]
  let b := localData h hm r pr lift act
  have higher : Higher data (h.inputs lift act) (m-1) :=
    VariableR301PlaceDepth.higher j ram w eL eD
  intro x hx
  exact VariableSplitFiltrationClosed.cutoff b (jets b rfl r higher) model hx

#print axioms cutoff
end
end Proofs.Beal.VariableR301PlaceCutoff
