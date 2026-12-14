module

public import Proofs.Beal.VariableSplitGraphCharacter
import Mathlib.Tactic

/-! # The explicit third class carries a nonzero character on every trivial twist -/

@[expose] public section
namespace Proofs.Beal.VariableSplitThirdTwist
open Polynomial VariableSplitThirdPair VariableSplitThirdData VariableCover VariableSplitThirdNonpower VariableSplitThirdClasses
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {k : Type*} [Field k]

local instance : Fact (Odd 29) := ⟨by decide⟩
variable [CharZero k] {d β c : k} [IsDedekindDomain (Cover 29 d)]

theorem chain (r : k) (hr : IsPrimitiveRoot r 29) (hb : β^2=d) (ne : β≠0)
    (hc : c^29=(2*β)^2)
    (obs : N r⁻¹ ≠ 0 ∧ D r⁻¹ ≠ 0 ∧ ∀ z : k, z^29 ≠ N r⁻¹ / D r⁻¹) :
    ∃ P Q : ClassGroup (Cover 29 d),
      P / rotateClass r hr.pow_eq_one P = VariableSplitStable.generator 29 β hb ∧
      Q / rotateClass r hr.pow_eq_one Q = P ∧
      VariableSplitSigned.signedCharacter 29 hb ne Q ≠ 1 := by
  refine ⟨Q₂ d β c r⁻¹,Q₃ d β c r⁻¹,?_,?_,?_⟩
  · simpa only [inv_inv] using second hb ne hc hr.inv
  · simpa only [inv_inv] using third hb ne hc hr.inv
  · intro trivial
    obtain ⟨z,hz⟩ := VariableSplitGraphCharacter.power hb ne hc hr.inv obs.1 obs.2.1 trivial
    exact obs.2.2 z hz

#print axioms chain

end
end Proofs.Beal.VariableSplitThirdTwist
