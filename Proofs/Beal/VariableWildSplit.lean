module

public import Proofs.Beal.VariableWildEven
public import Proofs.Beal.VariableConductorSplitModels
import Mathlib.Tactic

/-! # Covering both parity cases for the order of q modulo p -/

@[expose] public section
namespace Proofs.Beal.VariableWildEven.Certificate
open NumberField VariableWitt VariableCusp VariableDetection VariableRealFactor
open VariableMultiples VariableAwayJointUnits
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
variable (C : Certificate p q)

def Coverage : Prop :=
  C.EvenTests ∨ (VariableSplitResidue.shiftCheck C.axis p q ∧
    VariableConductorResidue.allCheck C.ram p q)

variable (cover : C.Coverage)
include C cover

theorem excluded_of_minus (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsCyclotomicExtension {p*q} ℚ E] {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K]
    (S : VariableWildSieve.Sieve (IsCyclotomicExtension.zeta_spec p ℚ K) C.control)
    (minus : NoInvertedClasses q (VariableAwayFields.j E C.range)) (norm : NormClasses q K) :
    Excluded p q := by
  rcases cover with even|⟨axis,ram⟩
  · exact C.excluded_even even E S minus norm
  let L := GaloisField q (p-1)
  obtain ⟨base⟩ := VariableSplitCriterion.primitive C.range
  have hv := IsCyclotomicExtension.zeta_spec p ℚ K
  intro a b c nz prim eq
  rcases C.points E S minus norm nz prim eq with ⟨P,P₀,g⟩ | ⟨r,_,P,P₀,g⟩
  · have nonzero (w : Roots p L) : VariableSplitWitt.Shift C.range .axis ho.out w.property :=
      VariableSplitResidue.shift_sound C.range ho.out w.property C.axisLift axis
    have tests := VariableSplitResidue.sound C.range ho.out base C.axisLift C.axisCheck
    exact VariableConductorAxis.Split.exclude E C.range hv .axis base C.layers nonzero tests minus g
  · exact VariableConductorSplitModels.exclude E C.range hv base C.layers minus C.control.dvd C.ramLift
      (fun w => VariableConductorResidue.all_good w.property ram) g

#print axioms excluded_of_minus
end
end Proofs.Beal.VariableWildEven.Certificate
