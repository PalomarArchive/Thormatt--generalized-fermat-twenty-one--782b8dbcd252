module

public import Proofs.Beal.VariableSplitGlobalVirtual
public import Proofs.Beal.VariableR203Weights
import Mathlib.Tactic

/-! # Separation of the global signed character from local torsion

Any nontrivial image has exact order 29. Thus its local exponent determines
the global exponent. The two exponents for local torsion are both absent
from the inverted virtual classes of conductor 203.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitGlobalCompare
open VariableR203OrbitUnits VariableSplitGlobalVirtual
open VariableCover VariableLocalization VariableKernel
noncomputable section
set_option maxHeartbeats 450000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

variable {σ : E ≃+* E} {n b : ℕ} {c : PowerClasses 29 E}
variable {L : Type*} [Field L]

def Allowed (σ : E ≃+* E) (c : PowerClasses 29 E) (f : E →+* L) : Prop :=
    powerMap 29 f (powerMap 29 σ.toRingHom c) = powerMap 29 f c ∨
    powerMap 29 f (powerMap 29 σ.toRingHom c) = powerMap 29 f c ^ 22

theorem allowed (f : E →+* L) (s : L →+* L) (comm : ∀ x, f (σ x) = s (f x))
    (h : powerMap 29 s (powerMap 29 f c) = powerMap 29 f c ∨
      powerMap 29 s (powerMap 29 f c) = powerMap 29 f c ^ 22) : Allowed σ c f := by
  have e : powerMap 29 f (powerMap 29 σ.toRingHom c) = powerMap 29 s (powerMap 29 f c) := by
    obtain ⟨x,rfl⟩ := VariableSplitInflation.onto c
    exact congrArg (VariableExclusion.powerClass 29)
      (show Units.map f.toMonoidHom (Units.map σ.toMonoidHom x) =
        Units.map s.toMonoidHom (Units.map f.toMonoidHom x) from Units.ext (comm x))
  unfold Allowed
  rw [e]
  exact h

theorem exponent (x : PowerClasses 29 L) (nz : x ≠ 1)
    (e : (x^b)^(2^n:ℕ) = x) : b*2^n ≡ 1 [MOD 29] := by
  rw [←pow_mul] at e
  have t := (pow_eq_pow_iff_modEq (x:=x) (n:=b*2^n) (m:=1)).mp (e.trans (pow_one x).symm)
  rwa [orderOf_eq_prime (classes_exponent x) nz] at t

variable (h : Candidate σ n c)
include h

theorem missing (w : b=1 ∨ b=22) (e : b*2^n ≡ 1 [MOD 29]) : c = 1 := by
  have wt : powerMap 29 σ.toRingHom c = c^b := by
    conv_rhs => rw [←h.weight]
    rw [←pow_mul,Nat.mul_comm,pow_eq_pow_of_modEq e (classes_exponent _),pow_one]
  obtain ⟨j,x,hj,hx,hc⟩ := h.good
  rw [←hc] at wt ⊢
  exact VariableR203Weights.missing hj h.tame hx (w.imp_right Or.inl) wt

theorem local_zero (f : E →+* L) (ok : Allowed σ c f) : powerMap 29 f c = 1 := by
  by_contra nz
  have e := congrArg (powerMap 29 f) h.weight
  rw [map_pow] at e
  have z : c = 1 := by
    rcases ok with t|t
    · rw [t] at e
      exact missing h (b:=1) (Or.inl rfl)
        (exponent (n:=n) _ nz (by rw [pow_one];exact e))
    · rw [t] at e
      exact missing h (b:=22) (Or.inr rfl) (exponent (n:=n) _ nz e)
  exact nz (by rw [z,map_one])

theorem endpoint (m : ℕ) (e : n = 28*m) : c = 1 := by
  apply missing h (b:=1) (Or.inl rfl)
  rw [one_mul,e,pow_mul]
  simpa only [one_pow] using (show 2^28 ≡ 1 [MOD 29] by decide).pow m

#print axioms allowed
#print axioms local_zero
#print axioms endpoint
end
end Proofs.Beal.VariableSplitGlobalCompare
