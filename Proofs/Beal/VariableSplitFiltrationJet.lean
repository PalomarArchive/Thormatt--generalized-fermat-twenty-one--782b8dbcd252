module

public import Proofs.Beal.VariableSplitFiltrationBlock
import Mathlib.Tactic

/-! # The first two blocks determine intrinsic digits modulo p²

Replacing X^(p−1) by −p sends the coefficient in position k and the
coefficient in position k+p−1 to a single digit. Equal local values
through depth p−1+n have identical first n such digits for n ≤ p−1.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationJet
open Polynomial VariableSplitFiltrationTop VariableSplitFiltrationReduce
  VariableSplitFiltrationBlock
noncomputable section
set_option maxHeartbeats 960000

variable {K : Type*} [Field K] {p n k : ℕ} {P : Place K p} {F G : ℤ[X]} {x : K}

def jet (p k : ℕ) (F : ℤ[X]) : ZMod (p^2) :=
  (F.coeff k : ZMod (p^2)) - p*(F.coeff (k+(p-1)) : ZMod (p^2))

theorem jet_sub (p k : ℕ) (F G : ℤ[X]) :
    jet p k (F-G) = jet p k F - jet p k G := by
  simp only [jet,coeff_sub,Int.cast_sub]
  ring

theorem jet_add (p k : ℕ) (F G : ℤ[X]) :
    jet p k (F+G) = jet p k F + jet p k G := by
  simp only [jet,coeff_add,Int.cast_add]
  ring

theorem jet_zero_of (ram : P.π^(p-1)= -(p:K)) (h : Near P (ev P F) (p-1+n))
    (hn : n≤p-1) (hk : k<n) : jet p k F = 0 := by
  have h0 := coeff_dvd ram (h.lower (Nat.le_add_right ..)) le_rfl (hk.trans_le hn)
  have h1 := coeff_dvd ram (step_near ram h) hn hk
  have d : ((p^2 : ℕ):ℤ) ∣ F.coeff k - p * F.coeff (k+(p-1)) := by
    rw [Nat.cast_pow,pow_two,show F.coeff k - p * F.coeff (k+(p-1)) =
        p * (step p F).coeff k by
      rw [coeff_step _ _ _ (hk.trans_le hn),mul_sub,Int.mul_ediv_cancel' h0]]
    exact mul_dvd_mul_left _ h1
  have q := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
  simpa [jet] using q

theorem jet_zero (ram : P.π^(p-1)= -(p:K)) (h : Near P (ev P F) (2*(p-1)))
    (hk : k<p-1) : jet p k F = 0 := by
  rw [two_mul] at h
  exact jet_zero_of ram h le_rfl hk

theorem jet_same (ram : P.π^(p-1)= -(p:K))
    (hF : Near P (x-ev P F) (2*(p-1))) (hG : Near P (x-ev P G) (2*(p-1)))
    (hk : k<p-1) : jet p k F = jet p k G := by
  rw [←sub_eq_zero,←jet_sub]
  apply jet_zero ram _ hk
  rw [map_sub,show ev P F - ev P G = (x-ev P G)-(x-ev P F) by ring]
  exact hG.sub hF

#print axioms jet_zero
#print axioms jet_same
end
end Proofs.Beal.VariableSplitFiltrationJet
