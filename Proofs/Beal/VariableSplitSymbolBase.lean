module

public import Proofs.Beal.VariableSplitFixedPrime
public import Proofs.Beal.VariableSplitLiftWeights
import Mathlib.Tactic

/-! # The cube of the exponent-176 automorphism at 2 and 29

Modulo a prime over 2 it acts as the third power of Frobenius.
Modulo a prime over 29 it acts as the identity.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolBase
open NumberField VariableR203OrbitUnits VariableSplitComplement
open scoped Pointwise
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

theorem cube (x : E) : (δ E ^ 3) x = δ E (δ E (δ E x)) := by
  rw [pow_succ',sq,AlgEquiv.mul_apply,AlgEquiv.mul_apply]

theorem cube_gen : (δ E ^ 3) • gen = gen^8 := by
  apply RingOfIntegers.coe_injective
  rw [map_pow]
  change (δ E ^ 3) generator = generator^8
  rw [cube,delta_pow E generator_primitive.pow_eq_one,map_pow,
    delta_pow E generator_primitive.pow_eq_one,map_pow,map_pow,
    delta_pow E generator_primitive.pow_eq_one,←pow_mul,←pow_mul]
  exact pow_eq_pow_of_modEq (by decide : 176*176*176 ≡ 8 [MOD 203]) generator_primitive.pow_eq_one

theorem frobenius_two (Q : Ideal O) [Q.IsPrime] (h : (2:O) ∈ Q) (x : O) :
    (δ E ^ 3) • x ∈ Q ↔ x ∈ Q := by
  let f := Ideal.Quotient.mk Q
  let : CharP (O ⧸ Q) 2 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr
    (by rw [←map_natCast f]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h)
  let a := MulSemiringAction.toRingHom Gal(E/ℚ) O (δ E ^ 3)
  let F := iterateFrobenius (O ⧸ Q) 2 3
  have eq : (f.comp a).toIntAlgHom = (F.comp f).toIntAlgHom := by
    apply generator_primitive.integralPowerBasis.algHom_ext
    rw [generator_primitive.integralPowerBasis_gen]
    change f ((δ E ^ 3) • gen) = (f gen)^8
    rw [cube_gen,map_pow]
  have e : f ((δ E ^ 3) • x) = (f x)^8 := DFunLike.congr_fun eq x
  rw [←Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.eq_zero_iff_mem (I:=Q) (a:=x)]
  change f _ = 0 ↔ f x = 0
  rw [e,pow_eq_zero_iff (by decide : 8 ≠ 0)]

theorem inertia (Q : Ideal O) [Q.IsPrime] (h : (29:O) ∈ Q) (x : O) :
    (δ E ^ 3) • x ∈ Q ↔ x ∈ Q := by
  have he (a : O) : δ E • a ∈ Q ↔ a ∈ Q := by
    have hd := VariableSplitFixedPrime.delta_inertia Q h a
    exact ⟨fun hh => sub_sub_cancel (δ E • a) a ▸ Q.sub_mem hh hd,
      fun hh => sub_add_cancel (δ E • a) a ▸ Q.add_mem hd hh⟩
  rw [pow_succ',sq,mul_smul,mul_smul,he,he,he]

#print axioms frobenius_two
#print axioms inertia

end
end Proofs.Beal.VariableSplitSymbolBase
