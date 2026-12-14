module

public import Proofs.Beal.VariableRamifiedSieve
import all Proofs.Beal.VariableRamifiedSieve
import Mathlib.Tactic

/-! # An auxiliary prime on the equal slope for conductor coefficient p

The sum is u^q. Dividing the two residues by p makes the square of p
times the square of their new sum a q-th power. The quadratic factor
loses p², so the existing character test applies with index k+1. This
rescaling also works when the sum vanishes at the auxiliary prime.
-/

@[expose] public section
namespace Proofs.Beal.VariableCoefficientSieve
open NumberField VariableRealFactor VariableRamifiedSieve
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

variable {p q k ℓ n : ℕ} [hq : Fact q.Prime] [hl : Fact ℓ.Prime]

private theorem scaled {equal : Bool} {s : Fin n → ZMod ℓ} (ok : Checks p q (k+1) ℓ equal s)
    {a b u : ZMod ℓ} (hab : IsCoprime a b) (hs : a+b=u^q)
    (power : ∀ i, ∃ y : ZMod ℓ, (p : ZMod ℓ)^(2*k)*((a+b)^2-(2-s i)*(a*b)) =
      twist equal (2-s i)*y^q) : False := by
  have hp : (p : ZMod ℓ) ≠ 0 := ok.1
  apply impossible ok (a := a/p) (b := b/p) (z' := u^2)
  · obtain ⟨x,y,hxy⟩ := hab
    refine ⟨x*p,y*p,?_⟩
    field_simp
    exact hxy
  · rw [← add_div,hs,pow_right_comm u 2 q]
    field_simp
  · intro i
    obtain ⟨y,hy⟩ := power i
    refine ⟨y,?_⟩
    rw [←hy,Nat.mul_add,Nat.mul_one,pow_add]
    field_simp

variable {K : Type*} [Field K] [NumberField K] [IsCMField K] {z : K} {a b u : ℤ}

/-- In the coefficient-p case the finite sieve uses k+1, where the real
power identity has multiplier p^(2k). -/
theorem exclude [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K] (hz : IsPrimitiveRoot z p)
    {s : Fin n → ZMod ℓ} (ok : Checks p q (k+1) ℓ true s) (hab : IsCoprime a b)
    (hs : a+b=u^q)
    (power : ∃ y : O K, (p:O K)^(2*k)*quadratic hz a b = (4-delta hz)*y^q) : False := by
  obtain ⟨y,hy⟩ := power
  apply scaled ok (a := (a:ZMod ℓ)) (b := (b:ZMod ℓ)) (u := (u:ZMod ℓ)) hab.intCast
  · rw [←Int.cast_add,hs,Int.cast_pow]
  · intro i
    obtain ⟨φ,hφ⟩ := place hz ok.1 ok.2.1 (s i) (ok.2.2.2.1 i).1 (ok.2.2.2.1 i).2
    refine ⟨φ y,?_⟩
    simpa only [quadratic,twist,ite_true,map_pow,map_add,map_sub,map_mul,map_natCast,
      map_intCast,map_ofNat,hφ] using congrArg φ hy

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 17) := ⟨by decide⟩
private instance : Fact (Nat.Prime 239) := ⟨by decide⟩

private theorem checks_239 : Checks 17 7 4 239 true ![46,185] := by decide +kernel

/-- The two traces in the prime field at 239 exclude the equal slope after
normalization of the real quadratic power with k=3. -/
theorem exclude_17_7 [IsCyclotomicExtension {17} ℚ K] (hz : IsPrimitiveRoot z 17)
    (hab : IsCoprime a b) (hs : a+b=u^7)
    (power : ∃ y : O K, (17:O K)^6*quadratic hz a b = (4-delta hz)*y^7) : False := by
  apply exclude hz (q:=7) (k:=3) (ℓ:=239) (s:=![46,185]) checks_239 hab hs
  simpa using power

#print axioms exclude
#print axioms checks_239
#print axioms exclude_17_7

end
end Proofs.Beal.VariableCoefficientSieve
