module

public import Proofs.Beal.VariableR301JacobiDigits
public import Proofs.Beal.VariableOrbitJacobiMoment
import Mathlib.Tactic

/-! # Detection of both Jacobi products at the place z = 4 -/

@[expose] public section
namespace Proofs.Beal.VariableR301JacobiLocal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitUnits VariableOrbitLocalMap VariableOrbitJacobiLog
open VariableR301Jacobi VariableR301JacobiDigits
scoped instance prime43 : Fact (Nat.Prime 43) := ⟨by decide⟩
set_option maxRecDepth 10000

theorem root : IsPrimitiveRoot (4:ZMod 43) 7 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide)
  intro k hk hlt
  interval_cases k <;> decide

def f : O 301 →+* D 43 :=
  (VariableOrbitLocalMap.deriv 43).toRingHom.comp
    (reduce (by decide : 301=7*43) (by decide) root 1).toRingHom

theorem f_gen : f (gen 301) = y (4:ZMod 43) := by
  change VariableOrbitLocalMap.deriv 43 (reduce (by decide : 301=7*43) (by decide) root 1 (gen 301)) = _
  rw [reduce_gen,Units.val_one,show (1:ZMod 301).val=1 by rfl,pow_one]
  rfl

theorem torsion_zero : ell 43 2 3 (T 43-1) = 0 := by
  have e := VariableOrbitJacobiMoment.delta_eq (4:ZMod 43) 2 3 (by decide) (by decide)
    root.pow_eq_one 0
  simpa only [pow_zero,one_mul,show VariableOrbitJacobiMoment.delta (4:ZMod 43) 2 3 7 0=0
    by decide] using e

theorem detect (k : ℕ) (hk : k=6 ∨ k=8) :
    ∃ l : B 43, Log (f (A k)) l ∧ ell 43 2 3 l = if k=6 then 20 else 6 := by
  refine ⟨_,product coeff moment moment_eq f f_gen (by decide) correlation
    (by decide) (weight k) (weight_coprime k hk),?_⟩
  rw [VariableOrbitJacobiMoment.detect moment (4:ZMod 43) 2 3 (by decide) (by decide)
    root.pow_eq_one]
  have d := digit k hk
  simp_rw [row_eq] at d
  exact d

#print axioms detect
#print axioms f_gen
#print axioms torsion_zero

end
end Proofs.Beal.VariableR301JacobiLocal
