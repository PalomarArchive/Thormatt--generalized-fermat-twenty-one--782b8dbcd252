module

public import Proofs.Beal.VariableSplitSymbolJetPlace
import Mathlib.Tactic

/-! # A logarithmic character at precision p² on formal lifts

The linear term of a positive relative change is exact through
weight one. For a change divisible by the local equation p+X^h
up to weight two, the projection of that term vanishes as well.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationLJet
open VariableSplitSymbolJets VariableSplitSymbolJetBound VariableSplitSymbolVariation
  VariableSplitSymbolJetProject VariableSplitSymbolJetLift VariableSplitSymbolJetLog
  VariableSplitSymbolJetResidue VariableSplitSymbolJetSymbol
noncomputable section
set_option maxHeartbeats 1200000

variable {p h l N M : ℕ} [Fact p.Prime] {a b f g F : S}

omit [Fact p.Prime] in
theorem J_add (f g : S) : J p h l (f+g)=J p h l f+J p h l g := by
  simp only [J,map_add]
  ring

theorem integral (j : Window p h l N) (x : Logs p h N a f) : At p 0 (J p h l f) :=
  j.project (j.log_bounds x.derivative ((x.zero j).mono (by decide))).2

def value (j : Window p h l N) (x : Logs p h N a f) : ZMod (p^2) :=
  red (integral j x)

theorem additive (j : Window p h l N) (x : Logs p h N a f) (y : Logs p h N b g) :
    value j (x.mul y) = value j x + value j y := by
  rw [value,value,value,←red_add,red_eq,J_add,sub_self]
  exact At.zero

theorem first (j : Window p h l N) (c : Change p h N f g F) :
    At p 2 (J p h l g - J p h l f - J p h l F) := by
  have r := (c.error j).sub c.positive.sq
  rw [R,add_sub_cancel_right,←mul_sub] at r
  have q := j.project r
  rw [J_two,J_sub,J_sub,mul_comm] at q
  apply recover (n:=2)
  · have := j.low
    have := j.high
    have := j.ram
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simpa using q

theorem change_zero (j : Window p h l N) (r : Relative p h N F) :
    At p 2 (J p h l F) := by
  obtain ⟨U,d,e⟩ := r.difference
  have t := j.project e
  rw [J_sub] at t
  simpa only [sub_add_cancel] using t.add (j.telescope (d.mono (by decide)))

theorem equal (j : Window p h l N) (x : Logs p h N a f) (y : Logs p h N b g)
    (r : Relative p h N (b-a)) : value j y=value j x := by
  obtain ⟨F,_,hr,c⟩ := changes j x y r
  rw [value,value,red_eq]
  simpa only [sub_add_cancel] using (first j c).add (change_zero j hr)

omit [Fact p.Prime] in
theorem trim (cut : N≤M) (x : Logs p h M a f) : Logs p h N a f :=
  ⟨⟨fun i hi => x.integral i (hi.trans cut),x.ne,x.inverse,x.fermat⟩,x.deriv,x.base⟩

#print axioms first
#print axioms additive
#print axioms equal
end
end Proofs.Beal.VariableSplitFiltrationLJet
