module

public import Proofs.Beal.VariableSplitThirdSpectrum
public import Proofs.Beal.VariableSplitThirdTwist
import Mathlib.Tactic

/-! # Two tame characters for local torsion

If the first branch character vanishes, the required scaling exists and
the third obstruction detects the last layer. Otherwise already the
first layer is saturated.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitThirdDichotomy
open VariableCover VariableLocalization VariableSplitThirdChain
open VariableSplitStable VariableSplitTorsion
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 5500

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Odd 29) := ⟨by decide⟩

variable {k : Type*} [Field k] [CharZero k] {d β : k}
    [IsDedekindDomain (Cover 29 d)]
    (r : k) (hr : IsPrimitiveRoot r 29) (hb : β^2=d) (ne : β ≠ 0)

local notation "G" => ClassGroup (Cover 29 d)
local notation "ρ" => rotateClass (d:=d) r hr.pow_eq_one
local notation "χ" => VariableSplitSigned.signedCharacter 29 hb ne
local notation "T" => generator 29 β hb

theorem twist (tr : χ T = 1) : ∃ c : k, c^29 = (2*β)^2 := by
  obtain ⟨u,hu,e⟩ := signed_generator (q:=29) hb ne
  rw [e] at tr
  obtain ⟨z,hz⟩ := (QuotientGroup.eq_one_iff _).mp tr
  change z^29 = u at hz
  refine ⟨(-(z:k))⁻¹,?_⟩
  rw [inv_pow,(show Odd 29 by decide).neg_pow,←Units.val_pow_eq_pow_val,hz,hu,neg_neg,inv_inv]

theorem fixed (nz : χ T ≠ 1) (n : ℕ) (x : G) (hx : (D ρ)^[n] x = 1) : ρ x = x := by
  induction n generalizing x with
  | zero =>
    change x = 1 at hx
    rw [hx,map_one]
  | succ n ih =>
    have h : D ρ x = 1 := faithful r hr hb ne nz _ (ih _ hx)
      (by rw [D_apply,map_div,invariant r hr hb ne,div_self'])
    exact (div_eq_one.mp h).symm

variable (σ : k →+* k) (hd : σ d = d) (hβ : σ β = β) (hs : σ r = r^2)
include hd hβ hs

theorem by_chain
    (step : ∀ c : k, c^29 = (2*β)^2 →
      ∃ P Q : G, P / ρ P = T ∧ Q / ρ Q = P ∧ χ Q ≠ 1)
    (n : ℕ) (x : G) (hx : (D ρ)^[n] x = 1) :
    powerMap 29 σ (χ x) = χ x ∨ powerMap 29 σ (χ x) = χ x^22 := by
  by_cases tr : χ T = 1
  · obtain ⟨c,hc⟩ := twist hb ne tr
    obtain ⟨P,Q,hP,hQ,nz⟩ := step c hc
    exact Or.inr (VariableSplitThirdSpectrum.value_iterate r hr hb ne P Q hP hQ nz
      σ hd hβ hs n x hx)
  · left
    obtain ⟨a,ha⟩ := fixed_power r hr hb ne x (fixed r hr hb ne tr n x hx)
    rw [←VariableSplitCoverAction.signed_character_map 29 σ hd ne ne hβ hb hb,ha,
      map_zpow (classMap 29 σ hd),VariableSplitThirdSpectrum.branch hb σ hd hβ]

theorem dichotomy (obs : VariableSplitThirdNonpower.N r⁻¹ ≠ 0 ∧
    VariableSplitThirdNonpower.D r⁻¹ ≠ 0 ∧ ∀ z : k,
      z^29 ≠ VariableSplitThirdNonpower.N r⁻¹ / VariableSplitThirdNonpower.D r⁻¹)
    (n : ℕ) (x : G) (hx : (D ρ)^[n] x = 1) :
    powerMap 29 σ (χ x) = χ x ∨ powerMap 29 σ (χ x) = χ x^22 :=
  by_chain r hr hb ne σ hd hβ hs (fun _ hc =>
    VariableSplitThirdTwist.chain r hr hb ne hc obs) n x hx

#print axioms dichotomy
#print axioms twist
#print axioms by_chain
end
end Proofs.Beal.VariableSplitThirdDichotomy
