module

public import Proofs.Beal.VariableConductorBranches
public import Proofs.Beal.VariableConductorSlope
public import Proofs.Beal.VariableFrobenius
public import Proofs.Beal.VariableRealUnit
import Mathlib.Tactic

/-! # Two remaining branches when q exactly divides p−1

A single auxiliary sieve is needed for the positive diagonal. The axis has
the usual real root. At infinity a conductor twist of unspecified exponent
less than q remains. No inversion of p−1 modulo q is used.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorRoots
open NumberField VariableRealFactor VariableQuotient VariableConductorMatrix
open VariableRamifiedSieve (Checks)

noncomputable section
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

def Sieve (p q : ℕ) : Prop :=
  ∃ (k ℓ n : ℕ) (_ : Fact ℓ.Prime) (s : Fin n → ZMod ℓ),
    (p:ZMod (q^2))^(2*k)*4^(q-1) = 1 ∧ Checks p q (k+1) ℓ true s

omit hq in
theorem smaller (hd : q ∣ p-1) : q < p := by
  have h := hp.out.one_lt
  have := Nat.le_of_dvd (show 0 < p-1 by omega) hd
  omega

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
variable {z : K} (hz : IsPrimitiveRoot z p)

def Branches (q : ℕ) (a b : ℤ) : Prop :=
  IsCoprime a b ∧ ∃ (u : ℤ) (y : O K), u ≠ 0 ∧ y ≠ 0 ∧
    ((¬ (p:ℤ) ∣ a+b) ∧ (q:ℤ)^2 ∣ a*b ∧ ¬ (q:ℤ) ∣ u ∧
      a+b=u^q ∧ quadratic hz a b=y^q ∨
     (p:ℤ) ∣ a+b ∧ (q:ℤ)^2 ∣ a+b ∧ (q:ℤ) ∣ u ∧ ¬ (q:ℤ) ∣ a*b ∧
      a+b=(p:ℤ)^(q-1)*u^q ∧ ∃ k < q, (p:O K)^(2*k)*quadratic hz a b=delta hz*y^q)

variable [IsCyclotomicExtension {p} ℚ K]
include hz

theorem real_branches (hl : 2 < q) (hd : q ∣ p-1) (hnd : ¬ q^2 ∣ p-1)
    (sieve : Sieve p q) (minus : NoInvertedClasses q K)
    (classes : NormClasses q K) (detect : Detection q K)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p=c^q) (hc : c ≠ 0) :
    Branches hz q a b := by
  have h := smaller hd
  have hpo := hp.out.odd_of_ne_two (hl.trans h).ne'
  have hqo := hq.out.odd_of_ne_two hl.ne'
  obtain ⟨hab,e,u,v,cases,hs,ram,hv,_,hu,_⟩ := VariableSum.integer_factors hpo hqo hg he hc
  have cop := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  have hy := quotient_power hpo hqo cop hz minus hg he hc
  have hf := VariableFrobenius.crossDifference_zero hz h hl hab hy
  have split := VariableConductorSlope.branches hl hd hnd (hq.out.coprime_iff_not_dvd.mp cop)
    hab cases he hs hv hf
  have hQ := quadratic_ne_zero hz hpo he hc
  refine ⟨hab,u,?_⟩
  rcases split with ⟨rfl,ha,hq'⟩ | ⟨rfl,ha⟩ | ⟨rfl,ha,hq',hn⟩
  · have hp' : ¬ (p:ℤ) ∣ a+b := fun d => Nat.zero_ne_one (ram.mpr d)
    simp only [mul_zero,pow_zero,one_mul] at hs
    obtain ⟨y,hY⟩ := VariableConductorBranches.axis_root hz hpo classes detect hab he hp' hs ha
    exact ⟨y,hu,fun d => hQ (by rw [hY,d,zero_pow hq.out.ne_zero]),.inl ⟨hp',ha,hq',hs,hY⟩⟩
  · obtain ⟨k,ℓ,n,prime,s,hk,ok⟩ := sieve
    have hp' : ¬ (p:ℤ) ∣ a+b := fun d => Nat.zero_ne_one (ram.mpr d)
    simp only [mul_zero,pow_zero,one_mul] at hs
    exact (VariableConductorBranches.rule_out_equal hz hpo hl hd classes detect hk ok hab he hp'
      hs ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans ha)).elim
  · obtain ⟨k,hk,y,hY⟩ := VariableConductorBranches.ramified_root hz hpo cop hl hd hnd
      classes detect hab he (ram.mp rfl) ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans ha) hn
    have nz := mul_ne_zero (pow_ne_zero (2*k)
      (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p:O K) ≠ 0)) hQ
    rw [mul_one] at hs
    exact ⟨y,hu,fun d => nz (by rw [hY,d,zero_pow hq.out.ne_zero,mul_zero]),
      .inr ⟨ram.mp rfl,ha,hq',hn,hs,k,hk,hY⟩⟩

#print axioms smaller
#print axioms real_branches
end
end Proofs.Beal.VariableConductorRoots
