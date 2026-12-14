module

public import Proofs.Beal.VariableWildSlope
import Mathlib.Tactic

/-! # What has to be checked at auxiliary primes

On the axis only the zero word may survive. On the two diagonal
models only constant words may survive. Applying the axis test at
(1,0) also certifies independence of the circular units modulo powers.
-/

@[expose] public section
namespace Proofs.Beal.VariableWildSieve
open NumberField VariableUnits VariableRealFactor VariableWildDisk
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
  [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
variable (C : Control p q)

structure Sieve : Prop where
  axis : ∀ {a b u : ℤ} {f : Word p q} {w : O K},
    IsCoprime a b → a+b=u^q → C.allowed f →
    quadratic hz a b = (unitWord hz f:O K)*w^q → f = 0
  positive : ∀ {a b : ℤ} {f : Word p q} {w : O K},
    IsCoprime a b → C.allowed f →
    quadratic hz a b = (4-delta hz)*(unitWord hz f:O K)*w^q →
    ∃ k : ZMod q, f = fun _ => k
  negative : ∀ {a b : ℤ} {f : Word p q} {w : O K},
    IsCoprime a b → C.allowed f →
    quadratic hz a b = delta hz*(unitWord hz f:O K)*w^q →
    ∃ k : ZMod q, f = fun _ => k

theorem basis (S : Sieve hz C) : Basis hz q := by
  apply representatives hz (hq.out.odd_of_ne_two C.large.ne')
  rintro f ⟨v,hv⟩
  have inv : (unitWord hz f:O K) * (↑(v⁻¹):O K)^q = 1 := by
    rw [hv,Units.val_pow_eq_pow_val,← mul_pow,Units.mul_inv,one_pow]
  have zero : (q:O K)^2 ∣ delta hz ^ 0 *
      ((unitWord hz f:O K) * (↑(v⁻¹):O K)^q) - delta hz ^ 0 * ((1:ℤ):O K) := by
    simp [inv]
  have hn : ¬ (q:ℤ) ∣ 1 := (Nat.prime_iff_prime_int.mp hq.out).not_dvd_one
  have hf := (local_word hz C f 0 0 (.inl rfl) (.inl rfl) _ _ hn zero).2
  apply S.axis (a:=1) (b:=0) (u:=1) (w:=(v⁻¹ : (O K)ˣ)) ⟨1,0,by simp⟩ (by simp) hf
  simp [quadratic,inv]

#print axioms basis
end
end Proofs.Beal.VariableWildSieve
