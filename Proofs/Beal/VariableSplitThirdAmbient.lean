module

public import Proofs.Beal.VariableSplitThirdUnramified
public import Proofs.Beal.VariableSplitThirdDichotomy
import Mathlib.Tactic

/-! # The torsion character in all of the local fields used by the descent -/

@[expose] public section
namespace Proofs.Beal.VariableSplitThirdAmbient
open Polynomial VariableSplitThirdPair VariableSplitThirdData VariableCover VariableLocalization VariableSplitThirdChain VariableAmbient
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {k : Type*} [Field k]

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Odd 29) := ⟨by decide⟩

variable {L : Type*} [Field L] [Finite L] [CharP L 29]
local notation "F" => VariableAmbient.T 29 L
variable {d β : VariableAmbient.T 29 L} [IsDedekindDomain (Cover 29 d)]
    (r : VariableAmbient.T 29 L) (hr : IsPrimitiveRoot r 29) (hb : β^2=d) (ne : β≠0)

local notation "χ" => VariableSplitSigned.signedCharacter 29 hb ne
local notation "delta" => D (rotateClass (d:=d) r hr.pow_eq_one)

theorem dichotomy (σ : F →+* F) (hd : σ d=d) (hβ : σ β=β) (hs : σ r=r^2)
    (n : ℕ) (x : ClassGroup (Cover 29 d)) (hx : (delta)^[n] x = 1) :
    powerMap 29 σ (χ x) = χ x ∨ powerMap 29 σ (χ x) = χ x ^ 22 :=
  VariableSplitThirdDichotomy.dichotomy r hr hb ne σ hd hβ hs
    (VariableSplitThirdUnramified.obstruction L _ hr.inv) n x hx

#print axioms dichotomy

end
end Proofs.Beal.VariableSplitThirdAmbient
