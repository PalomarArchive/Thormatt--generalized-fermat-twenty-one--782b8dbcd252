module

public import Proofs.Beal.VariableR203Jacobi
import Mathlib.Tactic

/-! # The weight-ten action on the Jacobi product -/

@[expose] public section
namespace Proofs.Beal.VariableR203JacobiEigen

open NumberField VariableR203OrbitUnits VariableR203Jacobi
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

def perm : Equiv.Perm Conductor where
  toFun := fun i => 176 * i
  invFun := fun i => 15 * i
  left_inv := fun i => by dsimp; rw [← mul_assoc,show (15*176 : Conductor) = 1 by decide, one_mul]
  right_inv := fun i => by dsimp; rw [← mul_assoc,show (176*15 : Conductor) = 1 by decide, one_mul]

theorem twist : ∀ i : Conductor, weight (perm i)*9 =
    weight i + (weight (perm i)*9/29)*29 := by decide +kernel

def carry : E :=
  ∏ i : Conductor, J (generator^(perm i).val) ^ (weight (perm i)*9/29)

theorem multiply (σ : E ≃+* E) (hs : σ generator = generator^176) :
    (A:E)^9 = σ (A:E) * carry^29 := by
  have coeA : (A:E) = ∏ i : Conductor, J (generator^i.val) ^ weight i := by
    change (algebraMap O E) A = _
    unfold A
    simp only [map_prod,map_pow,map_J]
    rfl
  rw [coeA]
  conv_lhs => rw [←Equiv.prod_comp perm (fun i : Conductor => J (generator^i.val)^weight i)]
  rw [← Finset.prod_pow, map_prod, carry,← Finset.prod_pow,←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : σ (generator^i.val) = generator^(perm i).val := by
    rw [map_pow, hs,←pow_mul,pow_eq_pow_mod _ generator_primitive.pow_eq_one]
    change _ = generator^(176*i : Conductor).val
    rw [ZMod.val_mul]
    rfl
  conv_lhs => rw [←pow_mul,twist,pow_add]
  rw [map_pow,map_J,h,←pow_mul]

theorem eigen (σ : E ≃+* E) (hs : σ generator = generator^176) :
    ∃ x : E, σ (A:E) = (A:E)^9 * x^29 := by
  have hn : (A:E) ≠ 0 := by exact_mod_cast nonzero
  have he := multiply σ hs
  have hc : carry ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (29:ℕ) ≠ 0),mul_zero] at he
    exact pow_ne_zero _ hn he
  exact ⟨carry⁻¹, by rw [he,mul_assoc,←mul_pow,mul_inv_cancel₀ hc,one_pow,mul_one]⟩

#print axioms eigen

end
end Proofs.Beal.VariableR203JacobiEigen
