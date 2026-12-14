module

public import Proofs.Beal.VariableR301PlaceTable
public import Proofs.Beal.VariableSplitFiltrationLFamily
import Mathlib.Tactic

/-! # Projected logarithms at conductor 301

Use the same three blocks for every required weight, including the
third-block contribution at the exceptional index 86.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceTableLog
open VariableR301PlaceTable VariableSplitSymbolJets VariableSplitSymbolJetBound
  VariableSplitSymbolJetPlace VariableSplitFiltrationTop VariableSplitFiltrationLFamily
open VariableSplitSymbolJetSymbol (Entry)
noncomputable section
set_option maxHeartbeats 1100000
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

def L (t : T) (k : ℕ) : Z :=
  scaled t 0 k - scaled t 1 (k+42) + scaled t 2 (k+84)

variable {f : S} {t : T} {k : ℕ} {K : Type*} [Field K] {P : Place K 43}
  {x : K} {m N M : ℕ} {a : Entry 43 42 N}

theorem projected (r : Reads f t) (hk : k≤9) :
    Holds (J 43 42 k f) (L t k) := by
  have t₀ := r.scaled 0 k (by omega) (.inl (by omega))
  have t₁ := r.scaled 1 (k+42) (by omega) (.inr (by decide))
  have t₂ := r.scaled 2 (k+84) (by omega) (.inr (by decide))
  rw [pow_zero,one_mul] at t₀
  rw [pow_one] at t₁
  rw [J,Nat.cast_ofNat]
  exact (t₀.sub t₁).add t₂

theorem model (hm : m=7 ∨ m=9) (j : Window 43 42 m N) (ram : P.π^(43-1)= -(43:K))
    (e : Models P a x) (r : Reads a.f t) (lo : 2≤k) (hi : k≤m) :
    Lchar P j k x=L t k := by
  rw [VariableSplitFiltrationLFamily.model j (by simpa using ram) e lo hi]
  exact (projected r (by omega)).value _

theorem primary (hm : m=7 ∨ m=9) (j : Window 43 42 m N) (w : Window 43 42 (m-1) M)
    (ram : P.π^(43-1)= -(43:K)) (e : Models P a x) (r : Reads a.f t) :
    VariableSplitFiltrationLCharacter.L P w x=L t (m-1) := by
  rw [←restrict j w (P:=P) (by simpa using ram) (by omega)]
  exact model hm j ram e r (by omega) (by omega)

#print axioms model
#print axioms primary
end
end Proofs.Beal.VariableR301PlaceTableLog
