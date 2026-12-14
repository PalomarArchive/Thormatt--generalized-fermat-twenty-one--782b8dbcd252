module

public import Proofs.Beal.Variable755Disk
public import Proofs.Beal.Variable755SievePlaces
import Mathlib.Tactic

/-! # The four exceptional directions and the real unit basis -/

@[expose] public section
namespace Proofs.Beal.Variable755Basis
open NumberField VariableUnits VariableRealFactor Variable755KernelData
open scoped Variable755Field
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
  [IsCyclotomicExtension {151} ℚ K] {z : K} (hz : IsPrimitiveRoot z 151)

theorem basis : Variable755Disk.Basis hz := by
  apply representatives hz (by decide : Odd 5)
  rintro f ⟨v,hv⟩
  have zero : (5:O K)^2 ∣ delta hz ^ 0 *
      ((unitWord hz f:O K) * (↑(v⁻¹):O K)^5) - delta hz ^ 0 * ((1:ℤ):O K) := by
    rw [hv,Units.val_pow_eq_pow_val,← mul_pow,Units.mul_inv]
    simp
  obtain ⟨_,k,i,j,t,rfl⟩ := Variable755Disk.local_word hz f 0 0 (.inl rfl) (.inl rfl)
    _ _ (by decide) zero
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Variable755SievePlaces.independent hz hv
  funext j
  simp [comb]

#print axioms basis
end
end Proofs.Beal.Variable755Basis
