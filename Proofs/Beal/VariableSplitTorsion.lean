module

public import Proofs.Beal.VariableSplitFixed
public import Proofs.Beal.VariableSplitStable
public import Proofs.Beal.VariableSplitSigned
public import Proofs.Beal.VariableKernel
import Mathlib.Tactic

/-! # The cyclic fixed subgroup at a rational branch

A rotation-fixed class is represented by a stable integral ideal. Its class
is therefore a power of the branch generator. The norm orbit kills the
generator by q. A nontrivial signed value detects all nontrivial powers.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitTorsion

open Polynomial VariableCover VariableSplitStable VariableSplitFactor VariableCyclic
open scoped nonZeroDivisors
noncomputable section

variable {k : Type*} [Field k] [CharZero k] {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
    {d β : k} [IsDedekindDomain (Cover q d)] (r : k) (hr : IsPrimitiveRoot r q)
    (hb : β^2=d) (ne : β ≠ 0)

local notation "χ" => VariableSplitSigned.signedCharacter q hb ne
local notation "T" => generator q β hb

omit [CharZero k] [Fact (Odd q)] in
include hr in
theorem killed : T^q = 1 := by
  let I := pointElement 0 β (at_branch q hb)
  have turn : turnIdeal d r hr (I : Ideal (Cover q d)) = I := turn_point d r hr β hb
  have eq := ideal_orbit d r hr (I : Ideal (Cover q d))
  have all (n : ℕ) : (turnIdeal d r hr)^[n] (I : Ideal (Cover q d)) = I :=
    Function.iterate_fixed turn n
  simp only [orbit,all,Finset.prod_const,Finset.card_range] at eq
  change (ClassGroup.mk0 I)^q=1
  rw [← map_pow,ClassGroup.mk0_eq_one_iff]
  change Submodule.IsPrincipal ((I : Ideal (Cover q d))^q)
  rw [← eq,← span_generator,Ideal.map_span,Set.image_singleton]
  exact ⟨_,rfl⟩

include hr ne in
theorem fixed_power (P : ClassGroup (Cover q d)) (h : rotateClass r hr.pow_eq_one P = P) :
    ∃ n : ℤ, P=T^n := by
  obtain ⟨I,eq,stable⟩ := VariableSplitFixed.stable_representative r hr hb ne P h
  rw [←eq]
  exact stable_power d r hr β hb ne I stable

theorem signed_generator :
    ∃ z : kˣ, (z:k) = -((2*β)^2)⁻¹ ∧ χ T = QuotientGroup.mk' (powers q k) z := by
  let p : k[X]⁰ := ⟨X-C β,mem_nonZeroDivisors_of_ne_zero (X_sub_C_ne_zero _)⟩
  refine ⟨VariableSplitSymbol.ratio ne p,VariableSplitSymbol.linear_branch ne _ rfl,?_⟩
  rw [generator,pointIdealClass,VariableSplitSigned.signedCharacter,ElevenKummerHom.descendIdealHom_mk0]
  exact congrArg (QuotientGroup.mk' (powers q k)) (VariableSplitSigned.generator_eq ne
    (pointElement 0 β (at_branch q hb)) p (pointNorm 0 β (at_branch q hb)))

include hr in
theorem invariant (P : ClassGroup (Cover q d)) :
    χ (rotateClass r hr.pow_eq_one P) = χ P := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  let e := rotation q d r hr.pow_eq_one
  change χ (ClassGroup.map e.toRingHom e.injective (ClassGroup.mk0 I))=_
  rw [ClassGroup.map_mk0 e.toRingHom e.injective I,VariableSplitSigned.signedCharacter,
    ElevenKummerHom.descendIdealHom_mk0,ElevenKummerHom.descendIdealHom_mk0]
  simp only [MonoidHom.comp_apply,VariableSplitSigned.idealCharacter,MonoidHom.coe_mk,OneHom.coe_mk]
  congr 2
  apply Subtype.ext
  change Submodule.IsPrincipal.generator (Ideal.relNorm k[X] ((I:Ideal (Cover q d)).map
    (rotation q d r hr.pow_eq_one)))=_
  rw [Ideal.relNorm_map_algEquiv]
  rfl

include hr in
theorem faithful (nonzero : χ T ≠ 1) (P : ClassGroup (Cover q d))
    (h : rotateClass r hr.pow_eq_one P = P) (zero : χ P = 1) : P=1 := by
  obtain ⟨n,rfl⟩ := fixed_power r hr hb ne P h
  rw [map_zpow,← orderOf_dvd_iff_zpow_eq_one,
    orderOf_eq_prime (VariableKernel.classes_exponent _) nonzero] at zero
  obtain ⟨a,ha⟩ := zero
  rw [ha,zpow_mul,zpow_natCast,killed r hr hb,one_zpow]

#print axioms killed
#print axioms fixed_power
#print axioms signed_generator
#print axioms invariant
#print axioms faithful

end
end Proofs.Beal.VariableSplitTorsion
