module

public import Proofs.Beal.VariableConductorCoverage
public import Proofs.Beal.VariableConductorRealRows

/-! # Prime-power coverage in the real degree-ten model -/

@[expose] public section
namespace Proofs.Beal.VariableConductorRealCover

set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

def keys : List ℕ := VariableConductorRealRows.keys

theorem verified : VariableConductorCoverage.verify true keys := by decide +kernel

theorem covers {n p f : ℕ} (hp : p.Prime) (hf : 0<f) (eq : n=p^f) (bound : n ≤ 46000)
    (h2 : ¬2 ∣ n) (_h11 : ¬11 ∣ n) (h23 : ¬23 ∣ n)
    (res : (n%11=1 ∨ n%11=10) ∧
      ∃ t : ℕ, t^2%23=((if true && n%11==10 then 22 else 1)*n)%23) :
    ∃ k ∈ keys, 1<k ∧ k ∣ n :=
  VariableConductorCoverage.covers verified hp hf eq bound h2 h23 res

#print axioms verified
#print axioms covers
end Proofs.Beal.VariableConductorRealCover
