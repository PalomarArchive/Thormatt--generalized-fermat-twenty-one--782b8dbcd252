module

public import Proofs.Beal.VariableSplitBranchDefect
public import Proofs.Beal.VariableSplitFixedContradiction
import Mathlib.Tactic

/-! # Nonzero branch defect after adjoining a q-th root

Fix the branch β over E and extend the constants to L. If a signed
value dies only after this extension, the global class admits division
by 1 − rotation over L. Every such division has nonzero defect for a
generator of the extension. We record the signed character of the
defect, even when the character kills the entire branch subgroup.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitPreimageDefect
open Polynomial VariableCover VariableLocalization VariableSplitCoverAction
  VariableSplitFixedContradiction
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 8500

variable {k E L : Type*} [Field k] [Field E] [Field L]
  [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L]
  {d : k} {β : E} (hβ : β^2=algebraMap k E d)
local notation "i" => algebraMap k L
local notation "j" => algebraMap E L

include hβ in
theorem square (L : Type*) [Field L] [Algebra E L] [Algebra k L] [IsScalarTower k E L] :
    (algebraMap E L β)^2=algebraMap k L d := by
  rw [←map_pow,hβ,←IsScalarTower.algebraMap_apply]

variable (τ : L →+* L) (fix : ∀ x : E, τ (algebraMap E L x) = algebraMap E L x)

include fix in
theorem fix_comp (k : Type*) [Field k] [Algebra k E] [Algebra k L] [IsScalarTower k E L] :
    τ.comp (algebraMap k L)=algebraMap k L := by
  rw [IsScalarTower.algebraMap_eq k E L]
  exact RingHom.ext fun x => fix _

variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)] [Fact (Irreducible (branchPoly d))]
  [IsDedekindDomain (Cover q d)]

theorem signed_base (L : Type*) [Field L] [Algebra E L] [Algebra k L] [IsScalarTower k E L]
    (P : ClassGroup (Cover q d)) :
    signedCharacter q (algebraMap E L β) (square hβ L) P =
      powerMap q (algebraMap E L) (signedCharacter q β hβ P) := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  rw [signedCharacter,signedCharacter,ElevenKummerHom.descendIdealHom_mk0,
    ElevenKummerHom.descendIdealHom_mk0]
  let p := normGenerator I
  have e : mappedPolynomial (RingHom.id k) p=p := Subtype.ext (Polynomial.map_id)
  have m := signed_map (RingHom.id k) (d:=d) rfl (algebraMap E L)
    (by rw [RingHom.comp_id,←IsScalarTower.algebraMap_eq k E L]) β hβ _ (square hβ L) rfl p
  rw [e] at m
  exact congrArg (QuotientGroup.mk' _) m

variable [CharZero L] [IsDedekindDomain (Cover q (algebraMap k L d))]
  (ne : β ≠ 0) (r : L) (hr : IsPrimitiveRoot r q) (tr : τ r=r)
  (desc : ∀ z : L, τ z=z → ∃ y : E, algebraMap E L y=z)

local notation "nb" => Iff.mpr (_root_.map_ne_zero j) ne
local notation "td" => DFunLike.congr_fun (fix_comp τ fix k) d
local notation "T" => classMap q τ (d:=i d) td

include tr ne desc fix in
theorem nonfixed (P : ClassGroup (Cover q d)) (nz : signedCharacter q β hβ P ≠ 1)
    (Q : ClassGroup (Cover q (i d)))
    (pre : Q / rotateClass r hr.pow_eq_one Q = classMap q i (d:=d) rfl P) :
    T Q ≠ Q := by
  intro same
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  let I' : (Ideal (Cover q (i d)))⁰ := ⟨(I:Ideal (Cover q d)).map (coverMap q i rfl),
    mem_nonZeroDivisors_of_ne_zero <| (Ideal.map_eq_bot_iff_of_injective
      (coverMap_injective q i (d:=d) rfl)).not.mpr (nonZeroDivisors.coe_ne_zero I)⟩
  rw [classMap,ClassGroup.map_mk0] at pre
  have inv : (I':Ideal (Cover q (i d))).map (coverMap q τ td)=I' := by
    change ((I:Ideal (Cover q d)).map _).map _=(I:Ideal (Cover q d)).map _
    rw [Ideal.map_map,cover_comp]
    generalize_proofs
    simp only [fix_comp τ fix k]
  obtain ⟨z,power,fixz⟩ := fixed_root (square hβ L) nb r hr τ td (fix β) tr I' inv Q pre same
  obtain ⟨y,rfl⟩ := desc z fixz
  have eq : VariableSplitSigned.idealCharacter (d:=i d) q nb I' =
      Units.map (j).toMonoidHom (idealCharacter q β hβ I) := by
    change VariableSplitSymbol.ratio nb (normGenerator I') =
      Units.map _ (signedSymbol β hβ (normGenerator I))
    let aux := mappedPolynomial i (normGenerator I)
    rw [VariableSplitSigned.generator_eq nb _ aux (by
      change Ideal.relNorm L[X] ((I:Ideal (Cover q d)).map (coverMap q i rfl))=_
      rw [←ideal_norm_commutes q i rfl,←span_generator,Ideal.map_span,Set.image_singleton]
      rfl)]
    exact VariableSplitLocalization.signed_map i (d:=d) rfl j
      (IsScalarTower.algebraMap_eq k E L).symm β hβ (square hβ L) nb rfl _
  rw [eq,←map_pow] at power
  have hy : y^q=(idealCharacter q β hβ I:E) := (j).injective power
  have ny : y ≠ 0 := by
    intro e
    apply Units.ne_zero (idealCharacter q β hβ I)
    rw [←hy,e,zero_pow (NeZero.ne q)]
  apply nz
  rw [signedCharacter,ElevenKummerHom.descendIdealHom_mk0]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨Units.mk0 y ny,Units.ext (by
    change ((Units.mk0 y ny)^q:Eˣ).val=_
    rw [Units.val_pow_eq_pow_val]
    exact hy)⟩

local notation "χ" => VariableSplitSigned.signedCharacter q (square hβ L) nb

include tr desc in
theorem defect (η : Lˣ) (he : (η:L) = ((2*j β)⁻¹)^2)
    (P : ClassGroup (Cover q d)) (nz : signedCharacter q β hβ P ≠ 1)
    (dies : powerMap q j (signedCharacter q β hβ P)=1) :
    ∃ Q : ClassGroup (Cover q (i d)),
      Q / rotateClass r hr.pow_eq_one Q = classMap q i (d:=d) rfl P ∧
      ∃ n : ℤ, ¬ (q:ℤ) ∣ n ∧ T Q/Q = (VariableSplitStable.generator q (j β) (square hβ L))^n ∧
        powerMap q τ (χ Q) / χ Q = (QuotientGroup.mk' (powers q L) η)^n := by
  rw [←signed_base hβ L] at dies
  obtain ⟨Q,pre⟩ := VariableSplitPreimage.divide r hr (j β) (square hβ L) P dies
  refine ⟨Q,pre,VariableSplitBranchDefect.nonzero r hr (square hβ L) nb τ td tr (fix β) η he Q ?_ ?_⟩
  · rw [pre]
    exact class_fixed q i rfl td (fix_comp τ fix k) P
  · exact nonfixed hβ τ fix ne r hr tr desc P nz Q pre

#print axioms defect
#print axioms signed_base
#print axioms nonfixed
end
end Proofs.Beal.VariableSplitPreimageDefect
