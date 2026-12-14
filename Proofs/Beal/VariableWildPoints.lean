module

public import Proofs.Beal.VariableWildSieve
public import Proofs.Beal.VariableWildConstant
public import Proofs.Beal.VariableConductorAxis
import Mathlib.Tactic

/-! # Real points for the variable-prime conductor criterion

Only a constant twist can remain on either diagonal. At infinity it
can be cleared at a bounded rational cost. At the positive diagonal
the statement explicitly isolates the required exclusion.
-/

@[expose] public section
namespace Proofs.Beal.VariableWildPoints
open NumberField VariableUnits VariableRealFactor VariableQuotient
open VariableWildDisk (Control)
open VariableWildSieve (Sieve basis)
open VariableConductorRoots (Branches)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
  [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
variable (C : Control p q)

theorem real_branches (S : Sieve hz C)
    (obstruct : ∀ {a b u : ℤ} {k : ZMod q} {w : O K},
      IsCoprime a b → a+b=u^q → (q:ℤ)^2 ∣ a-b → ¬ (p:ℤ) ∣ a+b →
      quadratic hz a b = (4-delta hz)*(unitWord hz (fun _ => k):O K)*w^q → False)
    (minus : NoInvertedClasses q K) (classes : NormClasses q K)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p=c^q) (hc : c ≠ 0) :
    Branches hz q a b := by
  have hpo := C.odd
  have hqo := hq.out.odd_of_ne_two C.large.ne'
  obtain ⟨hab,e,u,v,cases,hs,ram,_,_,hu,_⟩ := VariableSum.integer_factors hpo hqo hg he hc
  have hy := quotient_power hpo hqo C.coprime hz minus hg he hc
  have hf := VariableFrobenius.crossDifference_zero hz C.smaller C.large hab hy
  have split := VariableWildSlope.trichotomy hz C (basis hz C S) classes hab cases he hs ram hf
  have hQ := quadratic_ne_zero hz hpo he hc
  refine ⟨hab,u,?_⟩
  rcases split with ⟨rfl,ha,hq',f,hf,y,eq⟩ | ⟨rfl,ha,f,hf,y,eq⟩ | ⟨rfl,ha,hq',hn,f,hf,w,eq⟩
  · have hp' : ¬ (p:ℤ) ∣ a+b := fun d => Nat.zero_ne_one (ram.mpr d)
    simp only [mul_zero,pow_zero,one_mul] at hs
    rw [one_mul] at eq
    have zero := S.axis hab hs hf eq
    have hY : quadratic hz a b = y^q := by simpa [zero,unitWord] using eq
    exact ⟨y,hu,fun d => hQ (by rw [hY,d,zero_pow hq.out.ne_zero]),.inl ⟨hp',ha,hq',hs,hY⟩⟩
  · simp only [mul_zero,pow_zero,one_mul] at hs
    obtain ⟨k,rfl⟩ := S.positive hab hf eq
    have hsum : ¬ (p:ℤ) ∣ a+b := fun d => Nat.zero_ne_one (ram.mpr d)
    exact (obstruct hab hs ha hsum eq).elim
  · obtain ⟨t,rfl⟩ := S.negative hab hf eq
    obtain ⟨k,hk,v,hv⟩ := VariableWildConstant.clear hz C.large C.dvd t
    let y := v*w
    have hY : (p:O K)^(2*k)*quadratic hz a b = delta hz*y^q := by
      rw [eq,show y=v*w from rfl,mul_pow v,←hv]
      ring
    have nz := mul_ne_zero (pow_ne_zero (2*k)
      (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p:O K) ≠ 0)) hQ
    rw [mul_one] at hs
    exact ⟨y,hu,fun d => nz (by rw [hY,d,zero_pow hq.out.ne_zero,mul_zero]),
      .inr ⟨ram.mp rfl,ha,hq',hn,hs,k,hk,hY⟩⟩

#print axioms real_branches
end
end Proofs.Beal.VariableWildPoints
