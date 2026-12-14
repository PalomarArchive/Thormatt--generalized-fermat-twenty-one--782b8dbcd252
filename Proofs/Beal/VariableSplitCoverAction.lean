module

public import Proofs.Beal.VariableSplitPreimage
public import Proofs.Beal.VariableSplitTorsion
import Mathlib.Tactic

/-! # Extending split cover classes and their signed values

The branch ratio is functorial even for divisors meeting a branch.
Reversing the designated branch inverts this character.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitCoverAction
open Polynomial VariableCover VariableLocalization VariableSplitSymbol ElevenBranchSymbol
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

variable {k L M : Type*} [Field k] [Field L] [Field M]
  {q : ℕ} {d : k} {e : L} {f : M}

section Compose
variable (q : ℕ) (i : k →+* L) (h : i d=e) (j : L →+* M) (t : j e=f)

theorem cover_comp :
    (coverMap q j t).comp (coverMap q i h) =
      coverMap q (j.comp i) ((congrArg j h).trans t) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro p
    change coverMap q j t (coverMap q i h (algebraMap k[X] _ p)) =
      coverMap q (j.comp i) ((congrArg j h).trans t) (algebraMap k[X] _ p)
    rw [map_base,map_base,map_base,Polynomial.map_map]
  · change coverMap q j t (coverMap q i h (x q d)) = coverMap q (j.comp i) ((congrArg j h).trans t) (x q d)
    rw [map_x,map_x,map_x]

theorem class_comp [NeZero q] [IsDedekindDomain (Cover q d)]
    [IsDedekindDomain (Cover q e)] [IsDedekindDomain (Cover q f)]
    (P : ClassGroup (Cover q d)) :
    classMap q j t (classMap q i h P) =
      classMap q (j.comp i) ((congrArg j h).trans t) P := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  rw [classMap,classMap,classMap,ClassGroup.map_mk0,ClassGroup.map_mk0,ClassGroup.map_mk0]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change ((I:Ideal (Cover q d)).map _).map _ = (I:Ideal (Cover q d)).map _
  rw [Ideal.map_map,cover_comp]

theorem class_fixed [NeZero q] [IsDedekindDomain (Cover q d)]
    [IsDedekindDomain (Cover q e)] {σ : L →+* L} (se : σ e=e)
    (si : σ.comp i=i) (P : ClassGroup (Cover q d)) :
    classMap q σ se (classMap q i h P) = classMap q i h P := by
  rw [class_comp]
  generalize_proofs
  subst_vars
  simp only [si]

end Compose

variable [CharZero k] [CharZero L] (i : k →+* L) (h : i d=e)
  {β : k} {b : L} (ne : β ≠ 0) (nb : b ≠ 0) (sign : i β=b)

include sign in
theorem side_map (p : k[X]⁰) :
    side nb (mappedPolynomial i p) = Units.map i.toMonoidHom (side ne p) := by
  classical
  let : Fact (Irreducible (X - C β)) := ⟨irreducible_X_sub_C β⟩
  let : Fact (Irreducible (X - C b)) := ⟨irreducible_X_sub_C b⟩
  let u := branchFreePart (X-C β) p
  have ep : u.eval β ≠ 0 := fun z => not_dvd_branchFreePart (X-C β) p (dvd_iff_isRoot.mpr z)
  have ee : (u.map i).eval b = i (u.eval β) := by rw [←sign,eval_map_apply]
  have nd : ¬X-C b ∣ u.map i := fun t =>
    (map_ne_zero i).mpr ep (ee.symm.trans (dvd_iff_isRoot.mp t))
  have eq : (mappedPolynomial i p:L[X]) =
      (X-C b)^multiplicity (X-C β) (p:k[X]) * u.map i := by
    change (p:k[X]).map i = _
    conv_lhs => rw [factor_branchFreePart (X-C β) p]
    rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,map_C,sign]
  have mult : multiplicity (X-C β) (p:k[X]) = multiplicity (X-C b) (mappedPolynomial i p:L[X]) := by
    have u := eq_rootMultiplicity_map (p:=(p:k[X])) i.injective β
    rw [sign,rootMultiplicity_eq_multiplicity,rootMultiplicity_eq_multiplicity,
      ite_eq_right (nonZeroDivisors.coe_ne_zero p),
      ite_eq_right (show (p:k[X]).map i ≠ 0 from nonZeroDivisors.coe_ne_zero (mappedPolynomial i p))] at u
    exact u
  apply Units.ext
  change (branchFreePart (X-C b) (mappedPolynomial i p)).eval b /
      (2*b)^multiplicity (X-C b) (mappedPolynomial i p:L[X]) =
    i (u.eval β / (2*β)^multiplicity (X-C β) (p:k[X]))
  rw [branchFreePart_eq_of_factor _ _ eq nd,ee,map_div₀,map_pow,map_mul,map_ofNat,sign,mult]

include sign in
theorem ratio_map (p : k[X]⁰) :
    ratio nb (mappedPolynomial i p)=Units.map i.toMonoidHom (ratio ne p) := by
  rw [ratio,ratio,MonoidHom.div_apply,MonoidHom.div_apply,_root_.map_div,
    side_map i ne nb sign,side_map i (neg_ne_zero.mpr ne) (neg_ne_zero.mpr nb)
      (by rw [map_neg,sign])]

variable (q) [NeZero q] [Fact (Odd q)] [IsDedekindDomain (Cover q d)]
    [IsDedekindDomain (Cover q e)] (hβ : β^2=d) (hb : b^2=e)

include sign in
theorem signed_character_map (P : ClassGroup (Cover q d)) :
    VariableSplitSigned.signedCharacter q hb nb (classMap q i h P) =
      powerMap q i (VariableSplitSigned.signedCharacter q hβ ne P) := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  rw [classMap,ClassGroup.map_mk0,VariableSplitSigned.signedCharacter,
    VariableSplitSigned.signedCharacter,ElevenKummerHom.descendIdealHom_mk0,
    ElevenKummerHom.descendIdealHom_mk0]
  simp only [MonoidHom.comp_apply,VariableSplitSigned.idealCharacter,MonoidHom.coe_mk,OneHom.coe_mk]
  let aux := mappedPolynomial i (normGenerator I)
  rw [VariableSplitSigned.generator_eq nb _ aux (by
    change Ideal.relNorm L[X] ((I:Ideal (Cover q d)).map (coverMap q i h))=_
    rw [←ideal_norm_commutes q i h,←span_generator,Ideal.map_span,Set.image_singleton]
    rfl)]
  exact congrArg (QuotientGroup.mk' _) (ratio_map i ne nb sign (normGenerator I))

theorem signed_neg (P : ClassGroup (Cover q d)) :
    VariableSplitSigned.signedCharacter q ((neg_sq β).trans hβ) (neg_ne_zero.mpr ne) P =
      (VariableSplitSigned.signedCharacter q hβ ne P)⁻¹ := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  rw [VariableSplitSigned.signedCharacter,VariableSplitSigned.signedCharacter,
    ElevenKummerHom.descendIdealHom_mk0,ElevenKummerHom.descendIdealHom_mk0]
  simp only [MonoidHom.comp_apply,VariableSplitSigned.idealCharacter,MonoidHom.coe_mk,
    OneHom.coe_mk,←map_inv,ratio,MonoidHom.div_apply,inv_div]
  simp only [neg_neg]

#print axioms class_fixed
#print axioms signed_character_map
#print axioms signed_neg
end
end Proofs.Beal.VariableSplitCoverAction
