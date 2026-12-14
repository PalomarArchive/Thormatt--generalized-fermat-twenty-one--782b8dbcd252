module

public import Proofs.Beal.Variable755Axis
public import Proofs.Beal.Variable755Basis
public import Proofs.Beal.Variable755Infinity
public import Proofs.Beal.VariableConductorAxis
import Mathlib.Tactic

/-! # The real branches at 151 and 5 -/

@[expose] public section
namespace Proofs.Beal.Variable755Points
open NumberField VariableUnits VariableRealFactor Variable755KernelData
open scoped Variable755Field
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
  [IsCyclotomicExtension {151} ℚ K] {z : K} (hz : IsPrimitiveRoot z 151)

open VariableQuotient (NoInvertedClasses quotient_power)

theorem real_branches (minus : NoInvertedClasses 5 K) (classes : NormClasses 5 K)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^151+b^151=c^5) (hc : c ≠ 0) :
    VariableConductorRoots.Branches hz 5 a b := by
  have hpo : Odd 151 := by decide
  have hqo : Odd 5 := by decide
  obtain ⟨hab,e,u,v,cases,hs,ram,_,_,hu,_⟩ := VariableSum.integer_factors hpo hqo hg he hc
  have hy := quotient_power hpo hqo (by decide) hz minus hg he hc
  have hf := VariableFrobenius.crossDifference_zero hz (by decide) (by decide) hab hy
  have split := Variable755Slope.trichotomy hz (Variable755Basis.basis hz) classes
    hab cases he hs ram hf
  have hQ := quadratic_ne_zero hz hpo he hc
  refine ⟨hab,u,?_⟩
  rcases split with ⟨rfl,ha,hq',m⟩ | ⟨rfl,ha,m⟩ | ⟨rfl,ha,hq',hn,m⟩
  · have hp' : ¬ (151:ℤ) ∣ a+b := fun d => Nat.zero_ne_one (ram.mpr d)
    simp only [mul_zero,pow_zero,one_mul] at hs
    obtain ⟨y,hY⟩ := Variable755Axis.axis hz hab hs m
    exact ⟨y,hu,fun d => hQ (by rw [hY,d]; norm_num),.inl ⟨hp',ha,hq',hs,hY⟩⟩
  · simp only [mul_zero,pow_zero,one_mul] at hs
    exact (Variable755Axis.positive hz hab hs ha m).elim
  · obtain ⟨k,hk,y,hY⟩ := Variable755Infinity.negative hz hab m
    have nz := mul_ne_zero (pow_ne_zero (2*k) (show (151:O K) ≠ 0 by norm_num)) hQ
    rw [mul_one] at hs
    exact ⟨y,hu,fun d => nz (by rw [hY,d]; norm_num),.inr ⟨ram.mp rfl,ha,hq',hn,hs,k,hk,hY⟩⟩

#print axioms real_branches
end
end Proofs.Beal.Variable755Points
