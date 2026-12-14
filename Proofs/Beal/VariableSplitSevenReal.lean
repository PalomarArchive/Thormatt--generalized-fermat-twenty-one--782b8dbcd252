module

public import Proofs.Beal.VariableSplitSevenClass
public import Proofs.Beal.VariableSplitSevenSlope
public import Proofs.Beal.VariableSplitCriterion
import Mathlib.Tactic

/-! # Real branches at the pair of primes 7 and 29 -/

@[expose] public section
namespace Proofs.Beal.VariableSplitSevenReal
open VariableSplitSevenClass
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

/-- The folded binomial differences yield a two by two unit matrix
with rows (18,24) and (23,18) modulo 29. The displayed dual inverts it. -/
def certificate : VariableFoldedMatrix.Certificate 7 29 where
  d := ![2472616,0,1978424,883568,883568,1978424,0]
  inv := ![4,5]
  dual := ![![19,23],![16,19]]
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem detect : VariableRealUnit.UnitDetection 29 B :=
  VariableFoldedMatrix.unit_detection (by decide) (by decide) (by decide) certificate

theorem tests : VariableDiagonalSieve.Tests hz 29 := by
  have s := VariableSieveCriterion.of_scalar hz (by decide) VariableSplitSevenSlope.scalar
  exact ⟨by decide,s.diagonal,s.axis,s.ramified⟩

theorem branches {a b c : ℤ} (prim : Int.gcd (Int.gcd a b) c = 1)
    (eq : a^7+b^7=c^29) (hc : c ≠ 0) : VariableRealUnit.RealBranches hz 29 a b :=
  VariableSplitCriterion.real_branches hz ⟨by decide,by decide⟩ (by decide)
    VariableSplitSevenSlope.slope tests minus VariableSplitSevenClass.norm detect prim eq hc

#print axioms detect
#print axioms tests
#print axioms branches

end
end Proofs.Beal.VariableSplitSevenReal
