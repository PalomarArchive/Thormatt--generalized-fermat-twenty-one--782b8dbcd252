module

public import Proofs.Beal.VariableSplitThirdSpectrum
public import Proofs.Beal.VariableFixed
import Mathlib.Tactic

/-! # Tame character of a globally divided class

At each step replace δ by (1+ρ)δ. It still intertwines ρ with ρ²,
and on the invariant character this replacement squares the value.
Cancellation of the rotation difference uses the nonsplit branch.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitGlobalWeight
open VariableCover VariableLocalization VariableSplitThirdChain
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

section Abstract
variable {J H : Type*} [CommGroup J] [Group H]
    (ρ : J →* J) (χ : J →* H) (inj : Function.Injective (D ρ))
    (inv : ∀ x, χ (ρ x) = χ x)

include inj inv

theorem relation (n : ℕ) (δ : J →* J) (conj : ∀ x, δ (ρ x) = ρ (ρ (δ x)))
    (x y : J) (e : δ ((D ρ)^[n] x) = (D ρ)^[n] y) : χ (δ x)^(2^n:ℕ) = χ y := by
  induction n generalizing δ with
  | zero =>
    change δ x = y at e
    rw [pow_zero,pow_one,e]
  | succ n ih =>
    let τ := δ * ρ.comp δ
    have tt (z : J) : τ z = δ z * ρ (δ z) := rfl
    have c (z : J) : τ (ρ z) = ρ (ρ (τ z)) := by
      rw [tt,tt,conj,map_mul,map_mul]
    have a (z : J) : D ρ (τ z) = δ (D ρ z) := by
      rw [D_apply,D_apply,tt,map_mul,map_div,conj,mul_comm (ρ (δ z)) (ρ (ρ (δ z))),
        mul_div_mul_right_eq_div]
    have b : τ ((D ρ)^[n] x) = (D ρ)^[n] y := by
      apply inj
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at e
      rw [a,e]
    have h := ih τ c b
    rw [tt,map_mul,inv,←pow_two,←pow_mul,←pow_succ'] at h
    exact h

end Abstract

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Odd 29) := ⟨by decide⟩

variable {k E : Type*} [Field k] [Field E] [Algebra k E]
    {d : k} [Fact (Irreducible (branchPoly d))] [IsDedekindDomain (Cover 29 d)]
    (r : k) (hr : IsPrimitiveRoot r 29) (β : E) (hb : β^2=algebraMap k E d)
    (s : k →+* k) (sd : s d = d) (sr : s r = r^2)
    (σ : E →+* E) (sq : σ.comp (algebraMap k E) = (algebraMap k E).comp s)
    (sb : σ β = β)

local notation "ρ" => rotateClass (d:=d) r hr.pow_eq_one
local notation "χ" => signedCharacter 29 β hb
local notation "δ" => classMap 29 s sd

include sr sq sb

theorem weight (n : ℕ) (P : ClassGroup (Cover 29 d))
    (fixed : δ ((D ρ)^[n] P) = (D ρ)^[n] P) :
    powerMap 29 σ (χ P) ^ (2^n:ℕ) = χ P := by
  have inv (x : ClassGroup (Cover 29 d)) : χ (ρ x) = χ x := by
    have h := VariableKernel.signed_isogeny r hr β hb x
    rw [map_div] at h
    exact (div_eq_one.mp h).symm
  rw [←signed_character_map 29 s sd σ sq β hb β hb sb]
  exact relation ρ χ (VariableFixed.isogeny_injective d r hr) inv n δ
    (VariableSplitThirdSpectrum.action r hr s sd sr) P P fixed

#print axioms relation
#print axioms weight
end
end Proofs.Beal.VariableSplitGlobalWeight
