module

public import Proofs.Beal.VariableModels
public import Proofs.Beal.VariableSeventeen
public import Proofs.Beal.Variable91Rank
public import Proofs.Beal.Variable91Residue
public import Proofs.Beal.Variable91ClassBound
public import Proofs.Beal.Variable91Norm
public import Proofs.Beal.Variable91ClassNumber

/-! # The generalized Fermat equation of signature (13,13,7)

The class number at conductor 91 is divisible by seven exactly once.
The square root of the involution rules out inverted seven-classes.
The real norm condition follows separately in degree six.
-/

@[expose] public section
namespace Proofs.Beal.Variable91

open NumberField VariableWitt VariableSeventeen Variable91ClassBound
open Variable91Zeta (E)

private instance : Fact (Odd 7) := ⟨by decide⟩

/-- No primitive solution in nonzero integers. -/
theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^13 + b^13 ≠ c^7 := by
  let B := CyclotomicField 13 ℚ
  let _ : IsCyclotomicExtension {13} ℚ B := CyclotomicField.isCyclotomicExtension 13 ℚ
  let _ : IsCyclotomicExtension {13*7} ℚ E := CyclotomicField.isCyclotomicExtension 91 ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField B (S := {13}) ⟨13,rfl,by decide⟩
  let _ := IsCyclotomicExtension.Rat.isCMField E (S := {91}) ⟨91,rfl,by decide⟩
  obtain ⟨w,hw,hneg⟩ := residue_root 7 (by decide : 0 < 6) (by decide : 13 ∣ 7^6+1)
  exact VariableModels.integer_excluded_of_minus E (by decide : 7 < 13) hw hneg
    (IsCyclotomicExtension.zeta_spec 13 ℚ B) (Variable91Rank.thirteen hw)
    (Variable91Residue.test hw hneg) scalar13_7 cert13_7
    (class_bound Variable91ClassNumber.class_number_sevens.2)
    (Variable91Norm.norm_classes B 7) nz prim

#print axioms integer_excluded

end Proofs.Beal.Variable91
