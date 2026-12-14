module

public import Proofs.Beal.VariableSplitSymbolJetScaleLog
public import Proofs.Beal.VariableSplitSymbolJetFirst
import Mathlib.Tactic

/-! # Tame equivariance of the corrected primitive on unit pairs

Each term in the ordinary wedge correction has weight i+(m−i)=m.
The remaining valuation wedge vanishes when both arguments are units.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetScaleWedge
open VariableSplitSymbolJetBound VariableSplitFiltrationTop VariableSplitFiltrationLParity
  VariableSplitFiltrationLFamily VariableSplitSymbolJetWedge VariableSplitSymbolJetFirst
  VariableSplitSymbolJetScaleLog
noncomputable section
set_option maxHeartbeats 1250000

variable {p h m N : ℕ} {K : Type*} [Field K] {P : Place K p} {x : K}

theorem zero_valuation (hx : UnitAt P x) (hy : UnitAt P (1-x)) (g : K → ZMod (p^2)) :
    VariableSplitFiltrationStep.wedge (V P) g x = 0 := by
  simp [VariableSplitFiltrationStep.wedge,V,show P.v x=0 from hx,show P.v (1-x)=0 from hy]

variable [Fact p.Prime]

theorem core_scale (j : Window p h m N) (ram : P.π^(p-1)= -(p:K))
    (hx : UnitAt P x) (hy : UnitAt P (1-x)) (σ : K ≃+* K) (k : ℤ)
    (w : (k:ZMod (p^2))^h=1)
    (sπ : Near P (σ P.π - k*P.π) (2*h)) (sv : ∀ x, 0≤P.v x → 0≤P.v (σ x)) :
    core m (fun i => Lchar P j i (σ x)) (fun i => Lchar P j i (1-σ x)) =
      (k:ZMod (p^2))^m * core m (fun i => Lchar P j i x) (fun i => Lchar P j i (1-x)) := by
  rw [show 1-σ x = σ (1-x) by rw [map_sub,map_one],core,core,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_Ico.mp hi
  have t : (k:ZMod (p^2))^m = (k:ZMod (p^2))^i * (k:ZMod (p^2))^(m-i) := by
    rw [←pow_add,Nat.add_sub_of_le (by omega)]
  dsimp only [det]
  rw [logarithm j ram hx σ k w sπ sv this.1 (by omega),
    logarithm j ram hy σ k w sπ sv this.1 (by omega),
    logarithm j ram hx σ k w sπ sv (i:=m-i) (by omega) (by omega),
    logarithm j ram hy σ k w sπ sv (i:=m-i) (by omega) (by omega),t]
  ring

theorem scale (j : Window p h m N) (ram : P.π^(p-1)= -(p:K))
    (hx : UnitAt P x) (hy : UnitAt P (1-x)) (σ : K ≃+* K) (k : ℤ)
    (w : (k:ZMod (p^2))^h=1)
    (sπ : Near P (σ P.π - k*P.π) (2*h)) (sv : ∀ x, 0≤P.v x → 0≤P.v (σ x)) :
    D P j (σ x)=(k:ZMod (p^2))^m*D P j x := by
  have alt := unit_auto σ sv hy
  rw [map_sub,map_one] at alt
  rw [D,D,zero_valuation hx hy,zero_valuation (unit_auto σ sv hx) alt,
    raw j ram hx hy σ k w sπ sv,core_scale j ram hx hy σ k w sπ sv]
  ring

#print axioms scale
end
end Proofs.Beal.VariableSplitSymbolJetScaleWedge
