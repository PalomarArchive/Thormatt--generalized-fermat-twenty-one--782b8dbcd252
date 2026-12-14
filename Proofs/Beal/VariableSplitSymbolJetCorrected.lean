module

public import Proofs.Beal.VariableSplitSymbolJetFirst
import Mathlib.Tactic

/-! # Five-term invariance of the base correction

Every correction in the base field is a determinant of two
multiplicative-to-additive characters. The weight coefficients
are independent of the argument of the symbol.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetCorrected
open VariableSplitSymbolJetBound VariableSplitSymbolJetWedge
  VariableSplitSymbolJetFirst VariableSplitSymbolCorrectedFive
  VariableSplitFiltrationTop VariableSplitFiltrationStep
  VariableSplitFiltrationLFamily
noncomputable section
set_option maxHeartbeats 1300000

variable {p h m N : ℕ} {K : Type*} [Field K]
  {L M : K → ZMod (p^2)}

theorem det_raw (l : Character L) (r : Character M) : Raw (wedge L M) := by
  intro x y hx hc hy hd _
  have t (a b : K) (s : a=1-b) : wedge L M a= -wedge L M b := by
    rw [s,wedge,wedge,sub_sub_cancel]
    ring
  rw [wedge_diff l r hx hc hy hd,t ((x-y)/x) (y/x) (by field_simp),
    t ((x-y)/(1-y)) ((1-x)/(1-y)) (by field_simp;ring),
    t ((x-y)/(x*(1-y))) (y*(1-x)/(x*(1-y))) (by field_simp;ring)]
  ring

theorem scale (b : ZMod (p^2)) (hL : Raw L) : Raw (fun x => b * L x) := by
  intro x y hx hc hy hd h
  linear_combination b * hL hx hc hy hd h

theorem combine (hL : Raw L) (hM : Raw M) : Raw (fun x => L x - M x) := by
  intro x y hx hc hy hd h
  linear_combination hL hx hc hy hd h - hM hx hc hy hd h

variable [Fact p.Prime] (P : Place K p) (j : Window p h m N)
  (ram : P.π^(p-1)= -(p:K))

include j in
theorem valuation : Character (V P) := by
  intro x y hx hy
  obtain ⟨a,s⟩ := VariableSplitFiltrationLCharacter.exists_model j P hx
  obtain ⟨b,t⟩ := VariableSplitFiltrationLCharacter.exists_model j P hy
  rw [V_model (s.mul t),V_model s,V_model t,show (a*b).v = a.v+b.v from rfl,
    Int.cast_add]

include ram in
theorem alternating :
    Raw (fun x => core m (fun i => Lchar P j i x) (fun i => Lchar P j i (1-x))) := by
  intro x y hx hc hy hd h
  unfold core
  rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib,←Finset.sum_sub_distrib,
    ←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  exact scale (↑(m-i:ℕ)) (det_raw (character j ram i) (character j ram (m-i))) hx hc hy hd h

include ram in
theorem raw : Raw (D P j) := by
  intro x y hx hc hy hd h
  have s := combine (scale m (VariableSplitSymbolJetRaw.raw P j ram))
    (scale (half p) (alternating P j ram)) hx hc hy hd h
  have t := det_raw (valuation P j) (character j ram m) hx hc hy hd h
  unfold D
  linear_combination s + t

#print axioms raw
end
end Proofs.Beal.VariableSplitSymbolJetCorrected
