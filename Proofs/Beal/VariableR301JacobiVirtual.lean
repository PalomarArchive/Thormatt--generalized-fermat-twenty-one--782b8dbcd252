module

public import Proofs.Beal.VariableR301Jacobi
public import Proofs.Beal.VariableOrbitJacobiVirtual
import Mathlib.Tactic

/-! # The two Jacobi products generate 43rd powers of ideals

One reduction at 3011 works for both weights. On the lower half of
each multiplicative translate, the weight sum is divisible by 43.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301JacobiVirtual
open NumberField VariableOrbitUnits VariableR301Jacobi
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2100

private instance : Fact (Nat.Prime 3011) := ⟨by norm_num⟩

def root : ZMod 3011 := 1024

theorem root_primitive : IsPrimitiveRoot root 301 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide : 0 < 301) (by decide +kernel) ?_
  intro k hk hlt
  have checked : ∀ i : Fin 301, 0 < i.val → root^i.val ≠ 1 := by decide +kernel
  exact checked ⟨k,hlt⟩ hk

theorem lookup : ∀ a : ZMod 301, a.val.Coprime 301 → (J (root^a.val) = 0 ↔ a.val < 151) := by
  apply by_rows
  intro i
  fin_cases i <;> decide +kernel

theorem opposite : ∀ i : ZMod 301, i.val.Coprime 301 →
    (-i).val.Coprime 301 ∧ (i.val < 151 → ¬ (-i).val < 151) := by decide +kernel

variable (k : ℕ) (hk : k=6 ∨ k=8)
include hk

theorem half : ∀ a : ZMod 301, a.val.Coprime 301 →
    43 ∣ ∑ i : ZMod 301, if (a*i).val < 151 then weight k i else 0 := by
  apply by_rows
  intro i
  rcases hk with rfl|rfl <;> fin_cases i <;> decide +kernel

theorem ideal_power : ∃ I : Ideal (O 301), Ideal.span {A k} = I^43 :=
  VariableOrbitJacobiVirtual.ideal_power coeff (weight k) (fun x => x.val < 151)
    (by decide) correlation (weight_coprime k hk) root_primitive (by decide)
    lookup opposite (half k hk)

#print axioms root_primitive
#print axioms lookup
#print axioms half
#print axioms ideal_power
end
end Proofs.Beal.VariableR301JacobiVirtual
