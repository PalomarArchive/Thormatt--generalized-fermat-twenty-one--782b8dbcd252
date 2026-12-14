module

public import Proofs.Beal.VariableRamifiedSieve
public import Proofs.Beal.VariableSieveCriterion
import Mathlib.Tactic

/-! # The ramified scalar exception at (7,7,11)

Modulo 121 the ramified equal-slope scalar is one. Two traces at
419 rule out the corresponding powers, including the infinite slope.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSieve77

open NumberField VariableScalarLift VariableRealFactor VariableSlopeSieve
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private instance : Fact (Nat.Prime 419) := ⟨by norm_num⟩

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {7} ℚ K] {z : K} (hz : IsPrimitiveRoot z 7)

theorem exceptional : EqualException 7 11 1 := by
  unfold EqualException
  decide +kernel

theorem ramified : RamifiedSieve hz 11 (4-delta hz) := by
  apply VariableRamifiedSieve.equal hz (q := 11) (k := 9) (m := 5) (ℓ := 419)
    (s := ![196,285]) (by decide)
  decide +kernel

theorem of_root : VariableSieveCriterion.Branches hz 11 where
  axis := fun h => ((show ¬AxisException 7 11 by unfold AxisException; decide +kernel) h).elim
  diagonal := fun h => ((show ¬EqualException 7 11 0 by unfold EqualException; decide +kernel) h).elim
  ramified := fun _ => ramified hz

scoped instance : IsCyclotomicExtension {7} ℚ (CyclotomicField 7 ℚ) :=
  CyclotomicField.isCyclotomicExtension 7 ℚ

theorem branches : VariableSieveCriterion.Branches
    (IsCyclotomicExtension.zeta_spec 7 ℚ (CyclotomicField 7 ℚ)) 11 := by
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField 7 ℚ)
    (S := {7}) ⟨7,rfl,by decide⟩
  exact of_root _

#print axioms exceptional
#print axioms ramified
#print axioms of_root
#print axioms branches

end Proofs.Beal.VariableSplitSieve77
