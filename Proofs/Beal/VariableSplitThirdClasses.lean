module

public import Proofs.Beal.VariableSplitGraphDoubled
public import Proofs.Beal.VariableSplitStable
import Mathlib.Tactic

/-! # Two actual class divisions at a place with trivial branch character -/

@[expose] public section
namespace Proofs.Beal.VariableSplitThirdClasses
open Polynomial VariableSplitThirdPair VariableSplitThirdData VariableCover VariableMumford VariableSplitGraphRotation VariableSplitGraphScale VariableSplitGraphDoubled
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {k : Type*} [Field k]

variable [CharZero k] {β d c w : k} [IsDedekindDomain (Cover 29 d)]

theorem first (hβ : β^2=d) (hb : β ≠ 0) (hc : c^29=(2*β)^2) :
    point d β c X 1 = VariableSplitStable.generator 29 β hβ := by
  rw [point,VariableSplitStable.generator,pointIdealClass,cl]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change graph 29 d (S c⁻¹ X) (C β*S c⁻¹ 1) = pointIdeal _ _ _
  rw [VariableSplitGraphScale.var,map_one,mul_one,adjust (inv_ne_zero (scaled_nonzero hb hc)),graph_span,
    point_generators,map_zero,sub_zero]
  rw [show atX 29 d X=x 29 d from eval₂_X ..,
    show atX 29 d (C β)=constMap 29 d β from eval₂_C ..]

omit [CharZero k] in
theorem degree₂ (w : k) : (poly w u₂).natDegree=14 :=
  VariableSplitGraphCoprime.table_degree _ 14 (by decide) (by decide) w

omit [CharZero k] in
theorem degree₃ (w : k) : (poly w u₃).natDegree=14 :=
  VariableSplitGraphCoprime.table_degree _ 14 (by decide) (by decide) w

omit [CharZero k] in
theorem monic₃ (w : k) : (poly w u₃).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 14 (degree₃ w).le
  rw [poly_coeff,show u₃[14]?.getD []=[1] by decide]
  simp [line]

abbrev Q₂ (d β c w : k) [IsDedekindDomain (Cover 29 d)] :=
  point d β c (poly w u₂) (poly w v₂)
abbrev Q₃ (d β c w : k) [IsDedekindDomain (Cover 29 d)] :=
  point d β c (poly w u₃) (poly w v₃)

theorem second (hβ : β^2=d) (hb : β ≠ 0) (hc : c^29=(2*β)^2)
    (hw : IsPrimitiveRoot w 29) :
    Q₂ d β c w / rotateClass w⁻¹ hw.inv.pow_eq_one (Q₂ d β c w) =
      VariableSplitStable.generator 29 β hβ := by
  rw [←first hβ hb hc]
  apply step hβ hb hc hw (s:= -1) (by norm_num)
    (VariableSplitThirdRelations.second hw) _ (VariableSplitThirdTransport.second hw)
    (ne_zero_of_natDegree_gt (show 0 < (poly w u₂).natDegree by rw [degree₂];decide)) X_ne_zero
  exact X_dvd_iff.mpr (by simp)

theorem third (hβ : β^2=d) (hb : β ≠ 0) (hc : c^29=(2*β)^2)
    (hw : IsPrimitiveRoot w 29) :
    Q₃ d β c w / rotateClass w⁻¹ hw.inv.pow_eq_one (Q₃ d β c w) = Q₂ d β c w :=
  step hβ hb hc hw (s:=1) (by norm_num) (VariableSplitThirdRelations.third hw)
    (VariableSplitThirdRelations.second hw).curve (VariableSplitThirdTransport.third hw)
    (monic₃ w).ne_zero (ne_zero_of_natDegree_gt (show 0 < (poly w u₂).natDegree by rw [degree₂];decide))

#print axioms first
#print axioms second
#print axioms third

end
end Proofs.Beal.VariableSplitThirdClasses
