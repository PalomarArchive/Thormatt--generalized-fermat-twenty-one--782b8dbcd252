module

public import Proofs.Beal.VariableConductorCoverage
public import Proofs.Beal.VariableConductorImaginaryRows

/-! # Prime-power coverage in the imaginary degree-ten model -/

@[expose] public section
namespace Proofs.Beal.VariableConductorImaginaryCover

set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

def keys : List ℕ := VariableConductorImaginaryRows.keys ++ [23,32,131,197,307,353,463]

theorem verified : VariableConductorCoverage.verify false keys := by decide +kernel

theorem covers {n p f : ℕ} (hp : p.Prime) (hf : 0<f) (eq : n=p^f) (bound : n ≤ 46000)
    (h2 : ¬2 ∣ n) (_h11 : ¬11 ∣ n) (h23 : ¬23 ∣ n)
    (res : (n%11=1 ∨ n%11=10) ∧
      ∃ t : ℕ, t^2%23=((if false && n%11==10 then 22 else 1)*n)%23) :
    ∃ k ∈ keys, 1<k ∧ k ∣ n :=
  VariableConductorCoverage.covers verified hp hf eq bound h2 h23 res

#print axioms verified
#print axioms covers
end Proofs.Beal.VariableConductorImaginaryCover
