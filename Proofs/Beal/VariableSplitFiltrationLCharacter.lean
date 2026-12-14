module

public import Proofs.Beal.VariableSplitFiltrationLJet
import Mathlib.Tactic

/-! # The local logarithmic character modulo p²

Represent a nonzero element by a Laurent monomial times an integral
polynomial unit. The projection is independent of the choice even
for the more general quotient representations used by the symbol.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationLCharacter
open VariableSplitFiltrationTop VariableSplitFiltrationReduce
  VariableSplitSymbolJetPolynomial VariableSplitSymbolJetBound
  VariableSplitSymbolJetLog VariableSplitSymbolJetPlace
open VariableSplitSymbolJetSymbol (Entry)
open Polynomial
noncomputable section
set_option maxHeartbeats 1100000

variable {p h l N M : ℕ} [Fact p.Prime] {K : Type*} [Field K]
  {P : Place K p} {x a : K} {F : ℤ[X]}

open Classical in
def L (P : Place K p) (j : Window p h l N) (x : K) : ZMod (p^2) :=
  if t : ∃ b : Entry p h N, Models P b x
  then VariableSplitFiltrationLJet.value j t.choose.logs
  else 0

theorem value (j : Window p h l N) (ram : P.π^(p-1)= -(p:K))
    {b : Entry p h N} (hb : Models P b x) :
    L P j x = VariableSplitFiltrationLJet.value j b.logs := by
  have t : ∃ b : Entry p h N, Models P b x := ⟨_,hb⟩
  rw [L,dite_eq_left t]
  exact VariableSplitFiltrationLJet.equal j b.logs t.choose.logs (hb.same j ram t.choose_spec).2

theorem value_trim (j : Window p h l N) (ram : P.π^(p-1)= -(p:K))
    {b : Entry p h M} (hb : Models P b x) (cut : N≤M) :
    L P j x = VariableSplitFiltrationLJet.value j
      (VariableSplitFiltrationLJet.trim cut b.logs) :=
  value j ram (b:=⟨b.v,b.a,b.f,VariableSplitFiltrationLJet.trim cut b.logs⟩) hb

omit [Fact p.Prime] in
theorem poly (j : Window p h l N) (k : ℤ)
    (ha : UnitAt P a) (e : Near P (a-ev P F) (2*h)) :
    UnitAt P (ev P F) ∧ ∃ b : Entry p h N, Models P b (P.π^k*a) := by
  have u : UnitAt P (ev P F) :=
    near_unit ha (by rw [←neg_sub a,Near,P.v.map_neg];exact e) (n:=2*h) (by have := j.high;omega)
  refine ⟨u,⟨k,series F,log h (series F),(unit_of_ev j u).logs j⟩,of_poly j _ u rfl ?_⟩
  change Near P (P.π^k*a/P.π^k-ev P F) _
  rwa [mul_div_cancel_left₀ _ (zpow_ne_zero _ P.uniform_ne)]

theorem formula (j : Window p h l N) (ram : P.π^(p-1)= -(p:K)) (k : ℤ)
    (ha : UnitAt P a) (e : Near P (a-ev P F) (2*h)) {f : VariableSplitSymbolJets.S}
    (g : Logs p h N (series F) f) :
    L P j (P.π^k*a)=VariableSplitFiltrationLJet.value j g := by
  let b : Entry p h N := ⟨k,series F,f,g⟩
  apply value j ram (b:=b)
  apply of_poly j _ (poly j k ha e).1 rfl
  change Near P (P.π^k*a/P.π^k-ev P F) _
  rwa [mul_div_cancel_left₀ _ (zpow_ne_zero _ P.uniform_ne)]

theorem unit_formula (j : Window p h l N) (ram : P.π^(p-1)= -(p:K))
    (ha : UnitAt P a) (e : Near P (a-ev P F) (2*h)) {f : VariableSplitSymbolJets.S}
    (g : Logs p h N (series F) f) :
    L P j a=VariableSplitFiltrationLJet.value j g := by
  simpa using formula j ram 0 ha e g

theorem exists_model (j : Window p h l N) (P : Place K p) (hx : x ≠ 0) :
    ∃ b : Entry p h N, Models P b x := by
  obtain ⟨k,a,ha,rfl⟩ := VariableSplitFiltrationStep.factor P hx
  obtain ⟨F,hF⟩ := approximate P (2*h) ha.int
  exact (poly j k ha hF).2

theorem character (j : Window p h l N) (ram : P.π^(p-1)= -(p:K)) :
    VariableSplitFiltrationStep.Character (L P j) := by
  intro x y hx hy
  obtain ⟨a,ha⟩ := exists_model j P hx
  obtain ⟨b,hb⟩ := exists_model j P hy
  rw [value j ram (ha.mul hb),value j ram ha,value j ram hb]
  exact VariableSplitFiltrationLJet.additive j a.logs b.logs

theorem strip (j : Window p h l N) (ram : P.π^(p-1)= -(p:K))
    (k : ℤ) (ha : UnitAt P a) : L P j (P.π^k*a)=L P j a := by
  obtain ⟨F,hF⟩ := approximate P (2*h) ha.int
  have g := (unit_of_ev j (poly j k ha hF).1).logs j
  rw [formula j ram k ha hF g,unit_formula j ram ha hF g]

theorem uniform (j : Window p h l N) (ram : P.π^(p-1)= -(p:K)) :
    L P j P.π=0 := by
  simpa [VariableSplitFiltrationStep.Character.one (character j ram)] using strip j ram 1 (show UnitAt P 1 by simp [UnitAt])

#print axioms value_trim
#print axioms formula
#print axioms character
#print axioms uniform
end
end Proofs.Beal.VariableSplitFiltrationLCharacter
