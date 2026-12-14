module

public import Proofs.Beal.VariableLocalization
public import Proofs.Beal.VariableSplitSigned
import Mathlib.Tactic

/-! # Localizing a nonsplit character in a field containing the two roots

The global branch factor maps to the product of the two local linear
factors. Their normalized leading values cancel. The remaining cofactor
evaluates to a unit at both roots, even after base change.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitLocalization

open Polynomial VariableCover VariableLocalization VariableSplitSymbol ElevenBranchSymbol
open scoped nonZeroDivisors
noncomputable section

variable {k l T : Type*} [Field k] [Field l] [CharZero l] [Field T] [Algebra k T]
    (q : ℕ) (i : k →+* l) {d : k} {e : l} (h : i d=e)
    [Fact (Irreducible (branchPoly d))]
    (f : T →+* l) (square : f.comp (algebraMap k T)=i)
    (B : T) (hB : B^2=algebraMap k T d) {b : l} (hb : b^2=e) (ne : b ≠ 0) (sign : f B=b)

include h square sign hb in
theorem signed_map (p : k[X]⁰) :
    ratio ne (mappedPolynomial i p)=Units.map f.toMonoidHom (signedSymbol B hB p) := by
  let aux : k[X]⁰ := ⟨branchFreePart (branchPoly d) p,
    mem_nonZeroDivisors_of_ne_zero (branchFreePart_ne_zero _ _)⟩
  have free : ¬branchPoly d∣(aux:k[X]) := not_dvd_branchFreePart _ _
  have fac : (p:k[X])=branchPoly d^multiplicity (branchPoly d) (p:k[X])*(aux:k[X]) :=
    factor_branchFreePart _ _
  have ev (v : T) : ((mappedPolynomial i aux):l[X]).eval (f v)=f (evalRoot v (aux:k[X])) := by
    change ((aux:k[X]).map i).eval (f v)=f ((aux:k[X]).eval₂ (algebraMap k T) v)
    rw [eval_map,←square,hom_eval₂]
  have ep : ((mappedPolynomial i aux):l[X]).eval b = f (evalRoot B (aux:k[X])) := by
    rw [←sign,ev]
  have en : ((mappedPolynomial i aux):l[X]).eval (-b) = f (evalRoot (-B) (aux:k[X])) := by
    rw [←sign,←map_neg,ev]
  have mf := congrArg (mapRingHom i) fac
  change (mappedPolynomial i p:l[X])=_ at mf
  simp only [map_mul,map_pow] at mf
  have bp : mapRingHom i (branchPoly d)=branchPoly e := by simp [branchPoly,h]
  rw [bp] at mf
  have nz : branchPoly e ≠ 0 := by
    intro he
    have hd : (branchPoly e).natDegree=2 := natDegree_X_pow_sub_C _
    rw [he,natDegree_zero] at hd
    contradiction
  let z : l[X]⁰ := ⟨branchPoly e,mem_nonZeroDivisors_of_ne_zero nz⟩
  have eq : mappedPolynomial i p = z^multiplicity (branchPoly d) (p:k[X]) * mappedPolynomial i aux :=
    Subtype.ext mf
  rw [eq,map_mul,map_pow,branch ne hb z rfl,one_pow,one_mul]
  apply Units.ext
  rw [Units.coe_map]
  change _=f _
  rw [unramified ne _ (by rw [ep,_root_.map_ne_zero]; exact (branch_kernel B hB _).not.mpr free)
    (by rw [en,_root_.map_ne_zero]; exact (branch_kernel (-B) (neg_square B hB) _).not.mpr free),
    ep,en,signed_of_factor B hB _ aux _ fac free,map_div₀]

variable [NeZero q] [Fact (Odd q)] [IsDedekindDomain (Cover q d)] [IsDedekindDomain (Cover q e)]
include square sign

theorem signed_character_map (P : ClassGroup (Cover q d)) :
    VariableSplitSigned.signedCharacter q hb ne (classMap q i h P) =
      powerMap q f (signedCharacter q B hB P) := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  rw [classMap,ClassGroup.map_mk0,VariableSplitSigned.signedCharacter,signedCharacter,
    ElevenKummerHom.descendIdealHom_mk0,ElevenKummerHom.descendIdealHom_mk0]
  simp only [MonoidHom.comp_apply,VariableSplitSigned.idealCharacter,idealCharacter,
    MonoidHom.coe_mk,OneHom.coe_mk]
  let aux := mappedPolynomial i (normGenerator I)
  rw [VariableSplitSigned.generator_eq ne _ aux (by
    change Ideal.relNorm l[X] ((I:Ideal (Cover q d)).map (coverMap q i h))=_
    rw [←ideal_norm_commutes q i h,←span_generator,Ideal.map_span,Set.image_singleton]
    rfl)]
  exact congrArg (QuotientGroup.mk' _) (signed_map i h f square B hB hb ne sign (normGenerator I))

theorem character_map (P : ClassGroup (Cover q d)) :
    VariableSplitSigned.curveCharacter q hb ne (classMap q i h P) =
      powerMap q f (curveCharacter q B hB P) := by
  change (VariableSplitSigned.signedCharacter q hb ne (classMap q i h P))^(q/2+1) =
    powerMap q f ((signedCharacter q B hB P)^(q/2+1))
  rw [signed_character_map q i h f square B hB hb ne sign,map_pow]

#print axioms signed_character_map
#print axioms character_map

end
end Proofs.Beal.VariableSplitLocalization
