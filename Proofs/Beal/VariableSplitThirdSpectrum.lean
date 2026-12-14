module

public import Proofs.Beal.VariableSplitThirdWeight
public import Proofs.Beal.VariableSplitTorsion
public import Proofs.Beal.VariableSplitCoverAction
public import Proofs.Beal.VariableSaturation
import Mathlib.Tactic

/-! # Local signed character on third-level torsion

A split cover admitting the two explicit division steps and a nonzero
third character has tame exponent 22 on all 29-primary torsion. This is
the inverse square of 2 modulo 29.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitThirdSpectrum
open Polynomial VariableCover VariableLocalization VariableSplitThirdChain
open VariableSplitStable VariableSplitFactor
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 6000

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Odd 29) := ⟨14,rfl⟩

variable {k : Type*} [Field k] [CharZero k] {d β : k}
    [IsDedekindDomain (Cover 29 d)]
    (r : k) (hr : IsPrimitiveRoot r 29) (hb : β^2=d) (ne : β ≠ 0)

local notation "G" => ClassGroup (Cover 29 d)
local notation "ρ" => rotateClass (d:=d) r hr.pow_eq_one
local notation "χ" => VariableSplitSigned.signedCharacter 29 hb ne
local notation "T₁" => generator 29 β hb

omit [CharZero k] in
theorem twice (hsq : (r^2)^29 = 1) (P : G) :
    rotateClass (r^2) hsq P = ρ (ρ P) := by
  have eq : (rotation 29 d r hr.pow_eq_one).toRingHom.comp
      (rotation 29 d r hr.pow_eq_one).toRingHom = (rotation 29 d (r^2) hsq).toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro p
      change scaleHom 29 d r hr.pow_eq_one (scaleHom 29 d r hr.pow_eq_one
        (algebraMap k[X] _ p)) = scaleHom 29 d (r^2) hsq (algebraMap k[X] _ p)
      rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
    · change scaleHom 29 d r hr.pow_eq_one (scaleHom 29 d r hr.pow_eq_one (x 29 d)) =
        scaleHom 29 d (r^2) hsq (x 29 d)
      rw [scale_x,map_mul,AlgHom.commutes,scale_x,scale_x,←mul_assoc,←map_mul,←map_mul,pow_two]
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  unfold rotateClass
  let e := rotation 29 d r hr.pow_eq_one
  let f := rotation 29 d (r^2) hsq
  rw [ClassGroup.map_mk0 f.toRingHom f.injective I,
    ClassGroup.map_mk0 e.toRingHom e.injective I,
    ClassGroup.map_mk0 e.toRingHom e.injective _]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change (I : Ideal (Cover 29 d)).map _ = ((I : Ideal (Cover 29 d)).map _).map _
  rw [Ideal.map_map,eq]

variable (T₂ T₃ : ClassGroup (Cover 29 d))
    (h₂ : T₂ / rotateClass r hr.pow_eq_one T₂ = generator 29 β hb)
    (h₃ : T₃ / rotateClass r hr.pow_eq_one T₃ = T₂)
    (nz : VariableSplitSigned.signedCharacter 29 hb ne T₃ ≠ 1)
include h₂ h₃ nz

theorem chain : Chain 29 ρ χ T₁ T₂ T₃ := by
  refine ⟨rotate_generator d r hr β hb, VariableSplitTorsion.fixed_power r hr hb ne,
    VariableSplitTorsion.killed r hr hb,h₂,h₃,?_,?_⟩
  · intro x
    rw [D_apply,_root_.map_div,VariableSplitTorsion.invariant r hr hb ne,div_self']
  · exact orderOf_eq_prime (VariableKernel.classes_exponent (χ T₃)) nz

local notation "H" => chain r hr hb ne T₂ T₃ h₂ h₃ nz
local notation "per" => VariableCyclic.class_period d r hr

theorem of_iterate (n : ℕ) (x : G) (hx : (D ρ)^[n] x = 1) : x ∈ torsion ρ := by
  induction n generalizing x with
  | zero =>
    change x = 1 at hx
    exact hx.symm ▸ (torsion ρ).one_mem
  | succ n ih => exact (H).saturated x (ih _ hx)

theorem of_power (m : ℕ) (x : G) (hx : x^(29^m : ℕ) = 1) : x ∈ torsion ρ :=
  VariableSaturation.subgroup_saturated (q:=29) Fact.out 1 (torsion ρ) ρ (stable ρ)
    (by simpa only [pow_one] using per) (H).saturated m x (by rw [hx];exact (torsion ρ).one_mem)

variable (σ : k →+* k) (hd : σ d = d) (hβ : σ β = β) (hs : σ r = r^2)

include hd hβ hs

local notation "δ" => classMap 29 σ hd

omit h₂ h₃ nz hβ [CharZero k] in
theorem action (x : G) : δ (ρ x) = ρ (ρ (δ x)) := by
  have sq : (r^2)^29=1 := by rw [←hs,←map_pow,hr.pow_eq_one,map_one]
  rw [rotate_commutes 29 σ hd r hr.pow_eq_one (r^2) sq hs,twice r hr sq]

omit h₂ h₃ nz hs [CharZero k] in
theorem branch : δ T₁ = T₁ :=
  point_class_map 29 σ hd 0 β (at_branch 29 hb) 0 β (at_branch 29 hb) (map_zero σ) hβ

theorem weight_torsion (x : G) (hx : x ∈ torsion ρ) : powerMap 29 σ (χ x)^4 = χ x := by
  rw [←VariableSplitCoverAction.signed_character_map 29 σ hd ne ne hβ hb hb]
  exact VariableSplitThirdWeight.weight H per δ (action r hr σ hd hs) (branch hb σ hd hβ) x hx

theorem value_torsion (x : G) (hx : x ∈ torsion ρ) : powerMap 29 σ (χ x) = χ x ^ 22 := by
  rw [←VariableSplitCoverAction.signed_character_map 29 σ hd ne ne hβ hb hb]
  exact VariableSplitThirdWeight.value H per δ (action r hr σ hd hs) (branch hb σ hd hβ) x hx

theorem weight_iterate (n : ℕ) (x : G) (hx : (D ρ)^[n] x = 1) :
    powerMap 29 σ (χ x)^4 = χ x :=
  weight_torsion r hr hb ne T₂ T₃ h₂ h₃ nz σ hd hβ hs x
    (of_iterate r hr hb ne T₂ T₃ h₂ h₃ nz n x hx)

theorem value_iterate (n : ℕ) (x : G) (hx : (D ρ)^[n] x = 1) :
    powerMap 29 σ (χ x) = χ x ^ 22 :=
  value_torsion r hr hb ne T₂ T₃ h₂ h₃ nz σ hd hβ hs x
    (of_iterate r hr hb ne T₂ T₃ h₂ h₃ nz n x hx)

theorem weight (m : ℕ) (x : G) (hx : x^(29^m : ℕ) = 1) : powerMap 29 σ (χ x)^4 = χ x :=
  weight_torsion r hr hb ne T₂ T₃ h₂ h₃ nz σ hd hβ hs x
    (of_power r hr hb ne T₂ T₃ h₂ h₃ nz m x hx)

theorem value (m : ℕ) (x : G) (hx : x^(29^m : ℕ) = 1) : powerMap 29 σ (χ x) = χ x ^ 22 :=
  value_torsion r hr hb ne T₂ T₃ h₂ h₃ nz σ hd hβ hs x
    (of_power r hr hb ne T₂ T₃ h₂ h₃ nz m x hx)

#print axioms chain
#print axioms value_iterate
#print axioms weight_iterate
#print axioms weight
#print axioms value
end
end Proofs.Beal.VariableSplitThirdSpectrum
