module

public import Proofs.Beal.VariableOrbitJacobiLog
import Mathlib.Tactic

/-! # The difference of two local coefficients as a finite Jacobi moment -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiMoment
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open TrivSqZeroExt VariableOrbitUnits VariableOrbitJacobiLog VariableOrbitLocalMap

variable {N p q : ℕ} [NeZero N] [Fact q.Prime] (moment : ZMod N → ZMod q)
  (z : ZMod q) (a b : ℕ)

def eps (n : ℕ) : ZMod q :=
  (if n % q = a then 1 else 0) - (if n % q = b then 1 else 0)

def delta (p : ℕ) (n : ℕ) : ZMod q := z^(n%p) * (eps a b (n+1)-eps a b n)

variable (ha : a<q-1) (hb : b<q-1) (hz : z^p=1)
include ha hb hz

theorem delta_eq (n : ℕ) : ell q a b ((y z).fst^n*(T q-1)) = delta z a b p n := by
  rw [y_fst,x,mul_pow,←map_pow,mul_assoc,←Algebra.smul_def,map_smul,smul_eq_mul,
    mul_sub,mul_one,←pow_succ,map_sub,ell_power ha hb,ell_power ha hb,delta,←pow_eq_pow_mod n hz]
  rfl

theorem row_eq (i : ZMod N) :
    ell q a b (atom moment z i) =
      (i.val:ZMod q) * ∑ d : ZMod N, moment d * delta z a b p (i.val*d.val) := by
  have eq : atom moment z i = (i.val:ZMod q) •
      ∑ d : ZMod N, moment d • ((y z).fst^(i.val*d.val) * (T q-1)) := by
    simp only [atom,Algebra.smul_def,map_natCast,pow_mul,←mul_assoc,←Finset.sum_mul]
    ring
  rw [eq,map_smul,smul_eq_mul,map_sum]
  simp only [map_smul,smul_eq_mul,delta_eq z a b ha hb hz]

theorem detect (weight : ZMod N → ℕ) :
    ell q a b (∑ i : ZMod N, (weight i:B q) * atom moment z i) =
      ∑ i : ZMod N, (weight i:ZMod q) * ((i.val:ZMod q) *
        ∑ d : ZMod N, moment d * delta z a b p (i.val*d.val)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←map_natCast (algebraMap (ZMod q) (B q)),←Algebra.smul_def,map_smul,smul_eq_mul,
    row_eq moment z a b ha hb hz]

#print axioms detect

end
end Proofs.Beal.VariableOrbitJacobiMoment
