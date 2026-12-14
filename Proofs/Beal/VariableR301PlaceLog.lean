module

public import Proofs.Beal.VariableR301PlaceAtoms
public import Proofs.Beal.VariableR301PlaceTable
import Mathlib.Tactic

/-! # From a differential congruence to all the logarithmic coefficients -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceLog
open VariableR301PlacePrime VariableR301PlaceAtoms VariableR301PlaceTable
open VariableSplitSymbolJets VariableSplitSymbolJetBound VariableSplitSymbolJetPolynomial
open VariableSplitSymbolJetResidue VariableSplitSymbolJetLog
open Polynomial
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

local notation "cf" => PowerSeries.coeff
variable {P Q : ℤ[X]} {x : K}

def Derivative (P Q : ℤ[X]) : Prop :=
  ∀ n : ℕ, n ≤ 93 → ((P*Q).coeff n:Z) = (P.coeff n:Z)*n

theorem int (n : ℤ) : Holds (n:ℚ) (n:Z) := ⟨_,red_int _⟩

theorem integral (P : ℤ[X]) (n : ℕ) :
    Holds (cf n (series P)) (P.coeff n:Z) := by rw [coeff_series]; exact int _

theorem error (e : Derivative P Q) : Bound 43 0 93 2 (D (series P) - series P * series Q) := by
  apply Bound.of_plain
  intro n hn
  rw [map_sub,coeff_D,←map_mul]
  have a := (integral P n).mul (Holds.nat n)
  have b := integral (P*Q) n
  apply (red_eq a.choose b.choose).mp
  rw [a.choose_spec,b.choose_spec,e n hn]

theorem differential (a : Model P x) (e : Derivative P Q) :
    Bound 43 0 93 2 (D (a.entry 9 (.inr rfl)).f - series Q) := by
  have t := (a.entry 9 (.inr rfl)).logs.inverse_integral.mul (error e)
  have eq : series P * D (a.entry 9 (.inr rfl)).f = D (series P) := (a.entry 9 (.inr rfl)).logs.deriv
  have ne : PowerSeries.constantCoeff (series P) ≠ 0 := (a.entry 9 (.inr rfl)).logs.ne
  change Bound 43 0 93 (0+2) ((series P)⁻¹ * (D (series P) - series P * series Q)) at t
  rw [←eq,←mul_sub,←mul_assoc,PowerSeries.inv_mul_cancel _ ne,one_mul] at t
  exact t

theorem constant (a : Model P x) :
    Holds (cf 0 (a.entry 9 (.inr rfl)).f) (((P.coeff 0:Z)^42-1)*1805) := by
  have e : cf 0 (a.entry 9 (.inr rfl)).f = (((P.coeff 0:ℚ)^42-1)/(42:ℕ)) := by
    change cf 0 (log 42 (series P)) = _
    rw [log,map_add,PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.constantCoeff_C,
      const_series,VariableSplitSymbolJetBound.integral,PowerSeries.coeff_mk]
    simp
  rw [e]
  have h := (((int (P.coeff 0)).pow 42).sub (Holds.nat 1)).divide
    (n:=42) (by decide) (by decide)
  rw [show inv 42 = 1805 by decide +kernel,Nat.cast_one,Nat.cast_one] at h
  exact h

theorem reads (a : Model P x) (e : Derivative P Q) {t : ℕ → ℕ}
    (base : (t 0:Z) = ((P.coeff 0:Z)^42-1)*1805)
    (positive : ∀ n : ℕ, 0<n → n≤93 → (t n:Z) = (Q.coeff n:Z)) :
    Reads (a.entry 9 (.inr rfl)).f (fun n => t n) := by
  intro n hn
  dsimp only
  by_cases hz : n=0
  · subst n
    rw [ite_eq_left rfl,base]
    exact constant a
  have h := (differential a e).plain n hn
  rw [map_sub] at h
  rw [ite_eq_right hz,mul_comm,←coeff_D,positive n (Nat.pos_of_ne_zero hz) hn]
  have f := integral Q n
  have g := (a.entry 9 (.inr rfl)).logs.derivative.plain n hn
  exact ⟨g,((red_eq g f.choose).mpr h).trans f.choose_spec⟩

#print axioms differential
#print axioms reads

end
end Proofs.Beal.VariableR301PlaceLog
