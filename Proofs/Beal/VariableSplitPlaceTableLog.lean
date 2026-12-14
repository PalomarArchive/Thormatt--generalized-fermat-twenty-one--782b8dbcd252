module

public import Proofs.Beal.VariableSplitPlaceTable
public import Proofs.Beal.VariableSplitFiltrationLFamily
import Mathlib.Tactic

/-! # Projected logarithms at conductor 203

Use the same three blocks for every required weight, including the
third-block contribution at the exceptional index 58.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceTableLog
open VariableSplitPlaceTable VariableSplitSymbolJets VariableSplitSymbolJetBound
  VariableSplitSymbolJetPlace VariableSplitFiltrationTop VariableSplitFiltrationLFamily
open VariableSplitSymbolJetSymbol (Entry)
noncomputable section
set_option maxHeartbeats 1100000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

def L (t : T) (k : ℕ) : Z :=
  scaled t 0 k - scaled t 1 (k+28) + scaled t 2 (k+56)

variable {f : S} {t : T} {k : ℕ} {K : Type*} [Field K] {P : Place K 29}
  {x : K} {a : Entry 29 28 75}

theorem projected (r : Reads f t) (hk : k≤19) :
    Holds (J 29 28 k f) (L t k) := by
  have t₀ := r.scaled 0 k (by omega) (.inl (by omega))
  have t₁ := r.scaled 1 (k+28) (by omega) (.inr (by decide))
  have t₂ := r.scaled 2 (k+56) (by omega) (.inr (by decide))
  rw [pow_zero,one_mul] at t₀
  rw [pow_one] at t₁
  rw [J,Nat.cast_ofNat]
  exact (t₀.sub t₁).add t₂

theorem model (j : Window 29 28 19 75) (ram : P.π^(29-1)= -(29:K))
    (e : Models P a x) (r : Reads a.f t) (lo : 2≤k) (hi : k≤19) :
    Lchar P j k x=L t k := by
  rw [VariableSplitFiltrationLFamily.model j (by simpa using ram) e lo hi]
  exact (projected r hi).value _

theorem primary (j : Window 29 28 19 75) (w : Window 29 28 18 74)
    (ram : P.π^(29-1)= -(29:K)) (e : Models P a x) (r : Reads a.f t) :
    VariableSplitFiltrationLCharacter.L P w x=L t 18 := by
  rw [←restrict j w (P:=P) (by simpa using ram) (by decide)]
  exact model j ram e r (by decide) (by decide)

#print axioms model
#print axioms primary
end
end Proofs.Beal.VariableSplitPlaceTableLog
