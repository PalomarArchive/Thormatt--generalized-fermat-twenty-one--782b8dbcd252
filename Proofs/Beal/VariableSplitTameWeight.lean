module

public import Proofs.Beal.VariableSplitTameSeries
public import Proofs.Beal.VariableLocalization
public import Proofs.Beal.VariableKernel
import Mathlib.Tactic

/-! # Global division characters for every tame exponent -/

@[expose] public section
namespace Proofs.Beal.VariableSplitTameWeight
open Polynomial VariableCover VariableLocalization VariableSplitThirdChain
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 6000

variable {k E : Type*} [Field k] [Field E] [Algebra k E] {q : ℕ} [NeZero q] {d : k}
    [IsDedekindDomain (Cover q d)] (r : k) (hr : IsPrimitiveRoot r q)
    (β : E) (hb : β^2=algebraMap k E d) (g : ℕ)

local notation "ρ" => rotateClass (d:=d) r hr.pow_eq_one
local notation "rot" => scaleHom q d r hr.pow_eq_one
local notation "G" => ClassGroup (Cover q d)

/-- Scaling by a power acts on ideal classes by iterating rotation. -/
theorem rotate_power (hg : (r^g)^q = 1) (P : G) :
    rotateClass (r^g) hg P = ρ^[g] P := by
  have e : scaleHom q d (r^g) hg = rot^g := by
    apply (basis q d).algHom_ext
    change scaleHom q d (r^g) hg (x q d) = (rot^g) (x q d)
    rw [scale_x,VariableCyclic.rot_x d r hr]
  have inj (m : ℕ) : Function.Injective (rot^m).toRingHom := by
    intro a b h
    change (rot^m) a = (rot^m) b at h
    rw [VariableCyclic.rot_iterate d r hr,VariableCyclic.rot_iterate d r hr] at h
    have i : Function.Injective rot := (rotation q d r hr.pow_eq_one).injective
    exact i.iterate m h
  have step (m : ℕ) : ∀ j : Function.Injective (rot^m).toRingHom,
      ClassGroup.map (rot^m).toRingHom j P = ρ^[m] P := by
    induction m with
    | zero => exact fun _ => ClassGroup.map_id P
    | succ m ih =>
      rw [Function.iterate_succ_apply',←ih (inj m),pow_succ']
      intro j
      exact (ClassGroup.map_map (rot^m).toRingHom (inj m) (rot).toRingHom
        (rotation q d r hr.pow_eq_one).injective P).symm
  have h : Function.Injective (scaleHom q d (r^g) hg).toRingHom :=
    (rotation q d (r^g) hg).injective
  change ClassGroup.map (scaleHom q d (r^g) hg).toRingHom h P = _
  revert h
  rw [e]
  exact step g

variable (s : k →+* k) (sd : s d = d) (sr : s r = r^g)
local notation "δ" => classMap q s sd

include sr in
theorem action (P : G) : δ (ρ P) = ρ^[g] (δ P) := by
  have hg : (r^g)^q = 1 := by rw [←sr,←map_pow,hr.pow_eq_one,map_one]
  rw [rotate_commutes q s sd r hr.pow_eq_one (r^g) hg sr,rotate_power r hr g hg]

variable [Fact (Odd q)] [Fact (Irreducible (branchPoly d))]
    (σ : E →+* E) (sq : σ.comp (algebraMap k E) = (algebraMap k E).comp s)
    (sb : σ β = β)

local notation "χ" => signedCharacter q β hb

include sr sq sb in
theorem weight (n : ℕ) (P : G) (fixed : δ ((D ρ)^[n] P) = (D ρ)^[n] P) :
    powerMap q σ (χ P) ^ (g^n : ℕ) = χ P := by
  have inv (Q : G) : χ (ρ Q) = χ Q := by
    have h := VariableKernel.signed_isogeny r hr β hb Q
    rw [_root_.map_div] at h
    exact (div_eq_one.mp h).symm
  rw [←signed_character_map q s sd σ sq β hb β hb sb]
  exact VariableSplitTameSeries.relation ρ χ inv (VariableFixed.isogeny_injective d r hr)
    g n δ (action r hr g s sd sr) P P fixed

#print axioms rotate_power
#print axioms action
#print axioms weight

end
end Proofs.Beal.VariableSplitTameWeight
