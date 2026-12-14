module

public import Proofs.Beal.VariableSplitSymbolBoundaryZero
public import Proofs.Beal.VariableSplitSymbolCorrectedFive
import Mathlib.Tactic

/-! # Comparison with the lifted character sum

The doubled-precision sum uses arbitrary lifts of the row coefficients.
After division by q its negative is the sum of the cyclic cochains. The
proof needs the first digit, the five-term relation at doubled precision
and a depth cutoff. The valuation and the residue projector enter only
through the local filtration.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolComparison
open VariableSplitSymbolCochain VariableSplitSymbolSwap
open VariableSplitSymbolCorrected VariableSplitSymbolCorrectedFive
open VariableSplitSymbolTorsionLift VariableSplitSymbolBoundaryZero
open VariableSplitFiltrationTop VariableSplitFiltrationResidue VariableSplitFiltration
noncomputable section
set_option maxHeartbeats 1000000

variable {q : ℕ} [Fact q.Prime] {K Ω I : Type*} [Field K] [Field Ω] [Algebra K Ω]

theorem up_sum (s : Finset I) (f : I → ZMod q) :
    up (∑ i ∈ s, f i) = ∑ i ∈ s, up (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [up_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,up_add,ih]

variable (u : Inputs q K Ω) [Fintype I]
  {x : I → K} {a : I → ZMod q} {b : I → ZMod (q^2)}
  {α β γ : I → Ω}

def residual (x : I → K) (b : I → ZMod (q^2)) (α β : I → Ω) :=
  ∑ i, b i * (u.D (x i) - u.det (x i) (α i) (β i))

theorem weighted (d : ∀ i, Data q Gal(Ω/K) u.ξ (α i) (β i) (γ i))
    (dx : ∀ i, (α i)^q = algebraMap K Ω (x i)) (lift : ∀ i, red (b i) = a i)
    {f : K → ZMod q} (model : u.Models f) :
    up (∑ i, a i * f (x i)) = up (∑ i, a i * C (d i) u.g) + residual u x b α β := by
  rw [up_sum,up_sum,residual,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←lift,mul_comm,←up_mul,model.2.2 (d i) (dx i),mul_comm (red (b i)),←up_mul,
    Inputs.value]
  ring

variable [NeZero (2 : ZMod q)] [CharZero Ω] [IsAlgClosed Ω]
  {P : Place K q} {A : Action P}

def Deep (P : Place K q) : Prop := ∀ f : K → ZMod q, u.Models f → Cut P f q

theorem comparison (odd : Odd q) (raw : Raw u.D) (small : Deep u P)
    (tame : Tame A) (orbit : Projected A x a) (bound : Closed x a)
    (d : ∀ i, Data q Gal(Ω/K) u.ξ (α i) (β i) (γ i))
    (dx : ∀ i, (α i)^q = algebraMap K Ω (x i)) (lift : ∀ i, red (b i) = a i) :
    up (∑ i, a i * C (d i) u.g) = -residual u x b α β := by
  obtain ⟨f,hf,r⟩ := corrected u odd raw
  have hz := VariableSplitSymbolBoundaryZero.vanish tame orbit bound r hf.1 hf.2.1 (small f hf)
  have hw := weighted u d dx lift hf
  rw [hz,up_zero] at hw
  exact eq_neg_of_add_eq_zero_left hw.symm

theorem detect (odd : Odd q) (raw : Raw u.D) (small : Deep u P)
    (tame : Tame A) (orbit : Projected A x a) (bound : Closed x a)
    (d : ∀ i, Data q Gal(Ω/K) u.ξ (α i) (β i) (γ i))
    (dx : ∀ i, (α i)^q = algebraMap K Ω (x i)) (lift : ∀ i, red (b i) = a i)
    (nz : residual u x b α β ≠ 0) : ∑ i, a i * C (d i) u.g ≠ 0 := by
  intro e
  have h := comparison u odd raw small tame orbit bound d dx lift
  rw [e,up_zero,eq_comm,neg_eq_zero] at h
  exact nz h

#print axioms weighted
#print axioms comparison
#print axioms detect
end
end Proofs.Beal.VariableSplitSymbolComparison
