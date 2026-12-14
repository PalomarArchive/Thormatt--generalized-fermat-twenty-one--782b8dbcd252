module

public import Proofs.Beal.VariableSplitVirtualBase
public import Proofs.Beal.VariableSplitInflation
import Mathlib.Tactic

/-! # Representatives virtual at every prime of conductor 203

Even if the original representative is only controlled away from 7,
the relative quotient has valuation zero at all primes over 7. Its
fifteenth power represents the original class by the negative sign.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitGlobalVirtual
open VariableR203OrbitUnits VariableSplitVirtualBase VariableSplitInflation
open VariableCover VariableLocalization
open VariableExclusion (Admissible powerClass)
noncomputable section

variable {σ j : E ≃+* E} {n : ℕ} {c : PowerClasses 29 E}

structure Candidate (σ : E ≃+* E) (n : ℕ) (c : PowerClasses 29 E) : Prop where
  tame : σ generator = generator^176
  weight : powerMap 29 σ.toRingHom c ^ (2^n : ℕ) = c
  good : ∃ (j : E ≃+* E) (x : Eˣ),
    j generator = generator^146 ∧ Admissible 29 j x ∧ powerClass 29 x = c

theorem representative (hj : j generator = generator^146) (sign : act j c = c⁻¹)
    {y : Eˣ} (hy : Away y) (eq : powerClass 29 y = c) :
    ∃ x : Eˣ, Admissible 29 j x ∧ powerClass 29 x = c := by
  refine ⟨_,relative hj hy 15,?_⟩
  rw [map_pow,_root_.map_div (powerClass 29) y (Units.map j.toMonoidHom y),←component,
    eq,sign,div_inv_eq_mul,halves]

theorem candidate (hj : j generator = generator^146) (hs : σ generator = generator^176)
    (wt : powerMap 29 σ.toRingHom c ^ (2^n : ℕ) = c) (sign : act j c = c⁻¹)
    (away : ∀ y, powerClass 29 y = c → Away y) : Candidate σ n c := by
  obtain ⟨y,hy⟩ := onto c
  obtain ⟨x,hx,e⟩ := representative hj sign (away y hy) hy
  exact ⟨hs,wt,j,x,hj,hx,e⟩

#print axioms representative
#print axioms candidate
end
end Proofs.Beal.VariableSplitGlobalVirtual
