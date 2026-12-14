module

public import Proofs.Beal.VariableModels
public import Proofs.Beal.VariableSeventeen
public import Proofs.Beal.VariableLocalRank
public import Proofs.Beal.Variable119ClassNumber
public import Proofs.Beal.VariableResidue

/-! # The generalized Fermat equation of signature (17,17,7)

The field with 7^16 elements contains a primitive 17th root of unity.
The eighth power of Frobenius inverts it. This realizes the two residue
tests at the same place of the conductor-119 field.
-/

@[expose] public section
namespace Proofs.Beal.Variable119

open VariableWitt VariableSeventeen VariableLocalRank

private instance : Fact (Odd 7) := ⟨by decide⟩

/-- No primitive solution in nonzero integers. -/
theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^17 + b^17 ≠ c^7 := by
  obtain ⟨w,hw,hneg⟩ := residue_root 7 (by decide : 0 < 8) (by decide : 17 ∣ 7^8+1)
  exact VariableModels.integer_excluded (q := 7) (by decide) hw hneg (seventeen hw)
    (VariableResidue.test hw hneg) scalar17_7 cert17_7
    Variable119ClassNumber.class_number_sevens nz prim

#print axioms integer_excluded

end Proofs.Beal.Variable119
