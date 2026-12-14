module

public import Proofs.Beal.VariableSplitSymbolJetBound
import Mathlib.Tactic

/-! # The character windows for both exceptional weights at 43 -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceWindow
open VariableSplitSymbolJetBound

theorem main (m : ℕ) (hm : m=7 ∨ m=9) : Window 43 42 m (m+84) :=
  ⟨by decide,rfl,by omega,by omega,rfl⟩

theorem low (m : ℕ) (hm : m=7 ∨ m=9) : Window 43 42 (m-1) (m-1+84) :=
  ⟨by decide,rfl,by omega,by omega,rfl⟩

#print axioms main
#print axioms low

end Proofs.Beal.VariableR301PlaceWindow
