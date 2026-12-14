module

public import Proofs.Beal.Variable755Points
public import Proofs.Beal.Variable755Digits
public import Proofs.Beal.Variable755Rank
public import Proofs.Beal.Variable755Ratio
public import Proofs.Beal.VariableConductorSplitModels
public import Proofs.Beal.VariableConductorCriterion
import Mathlib.Tactic

/-! # The generalized Fermat equation of signature (151,151,5)

The conductor degree is divisible by 25. The two class conditions follow
from the exact five-part in a tame field. The local unit equations retain
four parameters. Ten places above 1511 suffice for their reduction.
-/

@[expose] public section
namespace Proofs.Beal.Variable755

open NumberField VariableWitt VariableCusp VariableDetection VariableRealFactor
open VariableMultiples VariableAwayJointUnits Variable755Digits Variable755Rank
open Variable755Field (E h)
open scoped Variable755Field
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

/-- No nonzero primitive signed solution exists. -/
theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^151 + b^151 ≠ c^5 := by
  let B := CyclotomicField 151 ℚ
  let _ : IsCyclotomicExtension {151} ℚ B :=
    CyclotomicField.isCyclotomicExtension 151 ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField B (S := {151}) ⟨151,rfl,by decide⟩
  let _ := IsCyclotomicExtension.Rat.isCMField E (S := {755}) ⟨755,rfl,by decide⟩
  have ho : Odd 5 := by decide
  let _ : Fact (Odd 5) := ⟨ho⟩
  let L := GaloisField 5 (151-1)
  obtain ⟨base⟩ := VariableSplitCriterion.primitive h
  have hv := IsCyclotomicExtension.zeta_spec 151 ℚ B
  have minus := Variable755Ratio.no_inverted
  intro eq
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp nz
  have br := Variable755Points.real_branches hv (VariableAwayFields.minus E h minus)
    Variable755Ratio.norm_classes prim eq hc
  rcases VariableConductorAxis.choose hv ho h.ne hab br with ⟨P,P₀,g⟩ | ⟨r,_,P,P₀,g⟩
  · have nonzero (w : Roots 151 L) : VariableSplitWitt.Shift h .axis ho w.property :=
      VariableSplitResidue.shift_sound h ho w.property axisLift151 axisShift151
    have tests := VariableSplitResidue.sound h ho base axisLift151 axisCheck151
    exact VariableConductorAxis.Split.exclude E h hv .axis base layers151 nonzero tests minus g
  · exact VariableConductorSplitModels.exclude E h hv base layers151 minus (by decide) ramLift151
      (fun w => VariableConductorResidue.all_good w.property ramAll151) g

theorem beal {A B C x y z : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (sig : (151 ∣ x ∧ 151 ∣ y ∧ 5 ∣ z) ∨ (5 ∣ x ∧ 151 ∣ y ∧ 151 ∣ z) ∨
      (151 ∣ x ∧ 5 ∣ y ∧ 151 ∣ z))
    (eq : A^x + B^y = C^z) : 1 < Finset.gcd {A, B, C} id :=
  multiples (p := 151) (q := 5) (fun nz prim => integer_excluded nz prim)
    (by decide) ha hb hc sig eq

theorem common_151_5 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^151 + B^151 = C^5) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor (fun nz prim => integer_excluded nz prim) ha hb hc eq

theorem left_151_5 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^5 + B^151 = C^151) : 1 < Finset.gcd {A, B, C} id :=
  common_divisor_left (fun nz prim => integer_excluded nz prim) (by decide) ha hb hc eq

theorem right_151_5 {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (eq : A^151 + B^5 = C^151) : 1 < Finset.gcd {A, B, C} id := by
  rw [Finset.insert_comm]
  exact left_151_5 hb ha hc ((add_comm _ _).trans eq)

#print axioms integer_excluded
#print axioms beal
#print axioms common_151_5
#print axioms left_151_5
#print axioms right_151_5
end Proofs.Beal.Variable755
