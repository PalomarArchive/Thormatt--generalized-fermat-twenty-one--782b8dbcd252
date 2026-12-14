module

public import Proofs.Beal.VariableSplitAuxiliary
import Mathlib.Tactic

/-! # A nontrivial 29th-power character at 463

On reducing a seventh root to 34 and a 29th root to 391+332√3,
the global circular product has character ξ⁴. Each exponent is
the least nonnegative representative of (i/7) a⁹ modulo 29,
where (i/7) denotes the Legendre symbol. The product has 168 factors.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitInvisible
open VariableSplitAuxiliary

set_option maxHeartbeats 3500000
set_option maxRecDepth 13000
set_option exponentiation.threshold 8000

/-- The nonzero squares modulo seven are 1, 2 and 4. -/
def weight (i a : ℕ) : ℕ :=
  ((if i = 1 ∨ i = 2 ∨ i = 4 then 1 else 28) * a^9)%29

def product (Z X : A) : A :=
  ∏ i : Fin 6, ∏ a : Fin 28,
    (1 - Z^(i.val+1) * X^(a.val+1)) ^ weight (i.val+1) (a.val+1)

def T : A := product (algebraMap F A z) xi

private def accum (f : ℕ → Pair) : ℕ → Pair
  | 0 => (1,0)
  | n+1 => mul (accum f n) (f (n+1))

private theorem ev_accum (f : ℕ → Pair) (m : ℕ) :
    ev (accum f m) = ∏ i : Fin m, ev (f (i.val+1)) := by
  induction m with
  | zero => simp [accum,ev_one]
  | succ m ih =>
    rw [accum,ev_mul,ih,Fin.prod_univ_castSucc]
    rfl

private def factors (i a : ℕ) : Pair :=
  pow (sub (1,0) (mul (pow (34,0) i) (pow (391,332) a))) (weight i a)

private theorem computed : accum (fun i => accum (factors i) 28) 6 = (370,153) := by
  decide +kernel

theorem value : T = ev (370,153) := by
  rw [←computed]
  simp only [T,product,ev_accum,factors,ev_pow,ev_sub,ev_mul,ev_xi,ev_base,z]
  rfl

theorem character : T ^ ((463^2-1)/29) = xi^4 := by
  have h : pow (370,153) ((463^2-1)/29) = pow (391,332) 4 := by decide +kernel
  rw [value,←ev_pow,h,ev_pow,ev_xi]

theorem nonpower : ¬∃ x : A, T = x^29 := by
  rintro ⟨x,hx⟩
  have nz : x ≠ 0 := by
    rintro rfl
    rw [value,zero_pow (by decide : 29 ≠ 0)] at hx
    exact (by decide +kernel : ev (370,153) ≠ 0) hx
  have h := character.symm
  rw [hx,←pow_mul,show 29*((463^2-1)/29)=463^2-1 by decide,fermat nz] at h
  exact (by decide : ¬ 29 ∣ 4) ((xi_prim.pow_eq_one_iff_dvd 4).mp h)

#print axioms value
#print axioms character
#print axioms nonpower

end Proofs.Beal.VariableSplitInvisible
