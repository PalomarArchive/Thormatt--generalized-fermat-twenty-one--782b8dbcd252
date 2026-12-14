module

public import Proofs.Beal.VariableSplitLeadingLaws
import Mathlib.Tactic

/-! # A branch-ratio root from the principal rotation identity

A principal multiplier for J/(ρJ·I) recovers a q-th root of the
actual signed ideal value of I. A multiplier for τJ/J has equal
orders on both sides at each τ-fixed branch.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitLeadingRoot
open Polynomial VariableCover VariableLocalization VariableSplitLeading
  VariableSplitLeadingLaws VariableCyclic ElevenKummerHom
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

variable {L : Type*} [Field L] [CharZero L] {q : ℕ} [NeZero q] [Fact (Odd q)]
  {d β : L} [IsDedekindDomain (Cover q d)] (hb : β^2=d) (ne : β ≠ 0)
  (r : L) (hr : IsPrimitiveRoot r q) (τ : L →+* L) (td : τ d=d) (tb : τ β=β)

local notation "R" => Cover q d
local notation "T" => coverMap q τ td
local notation "ρ" => rotation q d r (IsPrimitiveRoot.pow_eq_one hr)
local notation "N" => Algebra.norm L[X] (S:=R)
local notation "χ" => VariableSplitSigned.idealCharacter (d:=d) q ne

variable {a b c : Cover q d}

theorem principal (na : a≠0) :
    (χ (principalIdeal a na) : L) = ratio hb ne a ^ q := by
  change (VariableSplitSymbol.ratio ne (normGenerator (principalIdeal a na)):L) = _
  rw [VariableSplitSigned.generator_eq ne _ (normPolynomial a na) (by
    change Ideal.relNorm L[X] (Ideal.span {a})=Ideal.span {N a}
    rw [Ideal.relNorm_singleton,Algebra.intNorm_eq_norm]),VariableSplitSymbol.ratio,
    MonoidHom.div_apply,Units.val_div_eq_div_val,power hb ne na,
    power ((neg_sq β).trans hb) (neg_ne_zero.mpr ne) na,ratio,div_pow]

theorem root (I J : (Ideal R)⁰) (na : a≠0) (nb : b≠0)
    (eq : Ideal.span {a} * (J:Ideal R) =
      Ideal.span {b} * ((I:Ideal R) * turnIdeal d r hr (J:Ideal R))) :
    (ratio hb ne a/ratio hb ne b)^q = (χ I:L) := by
  let W : (Ideal R)⁰ := ⟨(J:Ideal R).map (ρ).toRingHom,
    mem_nonZeroDivisors_iff_ne_zero.mpr <|
      (Ideal.map_eq_bot_iff_of_injective (ρ).injective).not.mpr (nonZeroDivisors.coe_ne_zero J)⟩
  have same : χ W = χ J := by
    apply VariableSplitSigned.generator_eq ne W (normGenerator J)
    change Ideal.relNorm L[X] ((J:Ideal R).map (ρ)) = _
    rw [Ideal.relNorm_map_algEquiv,span_generator]
  have h : principalIdeal a na * J = principalIdeal b nb * (I*W) := Subtype.ext eq
  have v := congrArg χ h
  rw [map_mul,map_mul,map_mul,same,←mul_assoc,mul_right_cancel_iff] at v
  have val := congrArg Units.val v
  rw [Units.val_mul,principal hb ne na,principal hb ne nb] at val
  rw [div_pow,val,mul_div_cancel_left₀ _ (pow_ne_zero q (ratio_ne hb ne nb))]

include tb in
omit [CharZero L] [Fact (Odd q)] in
theorem same_order (J : (Ideal R)⁰) (na : a≠0) (nb : b≠0)
    (eq : Ideal.span {a} * (J:Ideal R).map T = Ideal.span {b} * (J:Ideal R)) :
    order β a = order β b := by
  let p := (normGenerator J : L[X])
  have np : p ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have nn : p.map τ ≠ 0 := nonZeroDivisors.coe_ne_zero (mappedPolynomial τ (normGenerator J))
  have t : p.rootMultiplicity β = (p.map τ).rootMultiplicity β := by
    simpa only [tb] using eq_rootMultiplicity_map (p:=p) τ.injective β
  have h := congrArg (Ideal.relNorm L[X]) eq
  rw [map_mul,map_mul,Ideal.relNorm_singleton,Ideal.relNorm_singleton,Algebra.intNorm_eq_norm,
    ←ideal_norm_commutes q τ td,←span_generator J,Ideal.map_span,Set.image_singleton,
    Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton] at h
  have h' : Associated (N b*p) (N a*p.map τ) := Ideal.span_singleton_eq_span_singleton.mp h.symm
  obtain ⟨u,hu⟩ := h'
  obtain ⟨z,hz,eu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have eq' : N a*p.map τ = C z * (N b*p) := by rw [mul_comm (C z),eu]; exact hu.symm
  have v := congrArg (rootMultiplicity β) eq'
  rw [rootMultiplicity_C_mul hz.ne_zero,
    rootMultiplicity_mul (mul_ne_zero (Algebra.norm_ne_zero_iff.mpr na) nn),
    rootMultiplicity_mul (mul_ne_zero (Algebra.norm_ne_zero_iff.mpr nb) np),t] at v
  exact Nat.add_right_cancel v

include tb in
theorem cancellation (J : (Ideal R)⁰) (na : a≠0) (nb : b≠0)
    (eq : Ideal.span {a} * (J:Ideal R).map T = Ideal.span {b} * (J:Ideal R)) :
    ratio hb ne (ρ a) * ratio hb ne b = ratio hb ne (ρ b) * ratio hb ne a := by
  have ep := same_order τ td tb J na nb eq
  have em := same_order τ td (show τ (-β)= -β by rw [map_neg,tb]) J na nb eq
  simp only [ratio,rotate _ _ r hr na,rotate _ _ r hr nb,ep,em]
  ring

#print axioms root
#print axioms same_order
#print axioms cancellation
end
end Proofs.Beal.VariableSplitLeadingRoot
