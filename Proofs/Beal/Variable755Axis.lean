module

public import Proofs.Beal.Variable755Slope
public import Proofs.Beal.Variable755SievePlaces
public import Proofs.Beal.Variable755Positive
import Mathlib.Tactic

/-! # The two disks away from the conductor at 151 -/

@[expose] public section
namespace Proofs.Beal.Variable755Axis
open NumberField VariableUnits VariableRealFactor Variable755KernelData
open scoped Variable755Field
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
  [IsCyclotomicExtension {151} ℚ K] {z : K} (hz : IsPrimitiveRoot z 151)

open Variable755Slope (Model)
variable {a b u : ℤ}

theorem axis (hab : IsCoprime a b) (hs : a+b=u^5) (m : Model hz a b 1) :
    ∃ w : O K, quadratic hz a b = w^5 := by
  obtain ⟨k,i,j,t,w,eq⟩ := m
  rw [one_mul] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Variable755SievePlaces.axis hz hab hs eq
  exact ⟨w,by simpa [unitWord,comb] using eq⟩

theorem positive (hab : IsCoprime a b) (hs : a+b=u^5) (ha : (5:ℤ)^2 ∣ a-b)
    (m : Model hz a b (4-delta hz)) : False := by
  obtain ⟨k,i,j,t,w,eq⟩ := m
  obtain ⟨rfl,rfl,rfl⟩ := Variable755SievePlaces.positive hz hab eq
  exact Variable755Positive.positive hz hab hs ha eq

#print axioms axis
#print axioms positive
end
end Proofs.Beal.Variable755Axis
