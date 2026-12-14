module

public import Proofs.Beal.VariableSplitSevenClass
public import Proofs.Beal.VariableR301Slope
public import Proofs.Beal.VariableSplitCriterion
import Mathlib.Tactic

/-! # Real branches at the primes 7 and 43 -/

@[expose] public section
namespace Proofs.Beal.VariableR301Real
open VariableSplitSevenClass
noncomputable section
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

/-- The folded differences give rows (16,5) and (11,16). Their
determinant is 29 modulo 43, and the displayed dual inverts them. -/
def certificate : VariableFoldedMatrix.Certificate 7 43 where
  d := ![-19123606916,0,-15334370660,-6825524384,-6825524384,-15334370660,0]
  inv := ![4,5]
  dual := ![![5,28],![10,5]]
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem detect : VariableRealUnit.UnitDetection 43 B :=
  VariableFoldedMatrix.unit_detection (by decide) (by decide) (by decide) certificate

theorem tests : VariableDiagonalSieve.Tests hz 43 := by
  have s := VariableSieveCriterion.of_scalar hz (by decide) VariableR301Slope.scalar
  exact ⟨by decide,s.diagonal,s.axis,s.ramified⟩

theorem cop : Nat.Coprime 43 (NumberField.classNumber B) := by rw [class_number]; decide

theorem branches {a b c : ℤ} (prim : Int.gcd (Int.gcd a b) c = 1)
    (eq : a^7+b^7=c^43) (hc : c ≠ 0) : VariableRealUnit.RealBranches hz 43 a b :=
  VariableSplitCriterion.real_branches hz ⟨by decide,by decide⟩ (by decide)
    VariableR301Slope.slope tests (VariableQuotient.NoInvertedClasses.of_coprime cop)
      (VariableRealFactor.NormClasses.of_full cop) detect prim eq hc

#print axioms detect
#print axioms tests
#print axioms branches

end
end Proofs.Beal.VariableR301Real
