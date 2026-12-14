module

public import Proofs.Beal.VariableModels
public import Proofs.Beal.VariableSeventeen
public import Proofs.Beal.Variable143Rank
public import Proofs.Beal.Variable143ClassNumber
public import Proofs.Beal.Variable143Residue

/-! # The generalized Fermat equation of signature (13,13,11)

The field with 11^12 elements contains a primitive 13th root of unity.
The sixth power of Frobenius inverts it. This realizes the two residue
tests at the same place of the conductor-143 field.
-/

@[expose] public section
namespace Proofs.Beal.Variable143

open VariableWitt VariableSeventeen Variable143Rank

private instance : Fact (Nat.Prime 13) := ⟨by decide⟩
private instance : Fact (Odd 11) := ⟨by decide⟩

/-- No primitive solution in nonzero integers. -/
theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^13 + b^13 ≠ c^11 := by
  obtain ⟨w,hw,hneg⟩ := residue_root 11 (by decide : 0 < 6) (by decide : 13 ∣ 11^6+1)
  exact VariableModels.integer_excluded (q := 11) (by decide) hw hneg (thirteen hw)
    (Variable143Residue.test hw hneg) scalar13_11 cert13_11
    Variable143ClassNumber.class_number_elevens nz prim

#print axioms integer_excluded

end Proofs.Beal.Variable143
