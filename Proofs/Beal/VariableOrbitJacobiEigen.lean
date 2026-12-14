module

public import Proofs.Beal.VariableOrbitJacobi
import Mathlib.Tactic

/-! # A Galois eigenvalue from a congruence on Jacobi weights -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiEigen
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitUnits VariableOrbitJacobi
variable {N q a d : ℕ} [NeZero N] (coeff weight : ZMod N → ℕ)
    (perm : Equiv.Perm (ZMod N))
    (lift : ∀ i, perm i = (a:ZMod N)*i)
    (twist : ∀ i, weight (perm i)*d = weight i + (weight (perm i)*d/q)*q)
    (σ : E N ≃+* E N) (hs : σ (generator N) = generator N^a)

def carry (q d : ℕ) : E N :=
  ∏ i : ZMod N, J coeff (generator N^(perm i).val) ^ (weight (perm i)*d/q)

include hs lift twist

theorem multiply :
    (A coeff weight:E N)^d = σ (A coeff weight:E N) * carry coeff weight perm q d ^ q := by
  have coeA : (A coeff weight:E N) =
      ∏ i : ZMod N, J coeff (generator N^i.val) ^ weight i := by
    change (algebraMap (O N) (E N)) (A coeff weight) = _
    unfold A
    simp only [map_prod,map_pow,map_J]
    rfl
  rw [coeA]
  conv_lhs => rw [←Equiv.prod_comp perm (fun i : ZMod N => J coeff (generator N^i.val)^weight i)]
  rw [←Finset.prod_pow,map_prod,carry,←Finset.prod_pow,←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : σ (generator N^i.val) = generator N^(perm i).val := by
    rw [map_pow,hs,←pow_mul,pow_eq_pow_mod _ (generator_primitive N).pow_eq_one,lift,
      ZMod.val_mul,ZMod.val_natCast,Nat.mod_mul_mod]
  conv_lhs => rw [←pow_mul,twist,pow_add]
  rw [map_pow,map_J,h,←pow_mul]

theorem eigen (hq : q ≠ 0) (nz : A coeff weight ≠ 0) :
    ∃ x : E N, σ (A coeff weight:E N) = (A coeff weight:E N)^d * x^q := by
  have hn : (A coeff weight:E N) ≠ 0 := by exact_mod_cast nz
  have he := multiply coeff weight perm lift twist σ hs
  have hc : carry coeff weight perm q d ≠ 0 := by
    intro h
    rw [h,zero_pow hq,mul_zero] at he
    exact pow_ne_zero _ hn he
  exact ⟨(carry coeff weight perm q d)⁻¹,
    by rw [he,mul_assoc,←mul_pow,mul_inv_cancel₀ hc,one_pow,mul_one]⟩

#print axioms eigen

end
end Proofs.Beal.VariableOrbitJacobiEigen
