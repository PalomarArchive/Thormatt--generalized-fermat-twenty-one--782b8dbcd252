module

public import Proofs.Beal.VariableSplitGlobalUnit
public import Proofs.Beal.VariableSplitInterpolation
import Mathlib.Tactic

/-! # Two representatives of the exceptional unit class

For negative centered weights, changing to the least nonnegative
representative adds exactly 29 to the exponent. The product thus
changes by a 29th power of an explicit integral unit. We transfer the
nonpower to the centered quotient and keep its depth-30 congruence.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitCentered
open NumberField VariableSplitVanishing
open VariableSplitInvisible (weight)
open VariableSplitGlobalUnit (word)
open scoped VariableSplitAuxiliary
noncomputable section
set_option maxHeartbeats 1000000

section Identity
variable {R : Type*} [CommRing R]

def carry (i a : ℕ) : ℕ := if weight i a ≤ 14 then 0 else 1

def correction (Z X : R) : R :=
  ∏ i : Fin 6, ∏ a : Fin 28,
    (1 - Z^(i.val+1)*X^(a.val+1)) ^ carry (i.val+1) (a.val+1)

theorem balance (i a : ℕ) :
    weight i a + exponent false i a = exponent true i a + carry i a * 29 := by
  have lt : weight i a < 29 := Nat.mod_lt _ (by decide)
  by_cases h : weight i a ≤ 14 <;> simp [exponent,carry,h]
  omega

theorem identity (Z X : R) :
    word Z X * product false Z X = product true Z X * correction Z X ^ 29 := by
  simp only [word,product,correction,←Finset.prod_pow,←Finset.prod_mul_distrib,
    ←pow_mul,←pow_add,balance]

end Identity

variable {E : Type*} [Field E] [NumberField E] {Z X : E}
variable (hZ : IsPrimitiveRoot Z 7) (hX : IsPrimitiveRoot X 29)

theorem factor (i : Fin 6) (a : Fin 28) :
    IsUnit (1 - hZ.toInteger^(i.val+1)*hX.toInteger^(a.val+1)) := by
  have hi : (i.val+1).Coprime 7 := (show ∀ n : Fin 6, (n.val+1).Coprime 7 by decide) i
  have ha : (a.val+1).Coprime 29 := (show ∀ n : Fin 28, (n.val+1).Coprime 29 by decide) a
  have h := VariableOrbit.primitive_product (hZ.pow_of_coprime _ hi)
    (hX.pow_of_coprime _ ha) (by decide)
  rw [←show h.toInteger = hZ.toInteger^(i.val+1)*hX.toInteger^(a.val+1)
      from RingOfIntegers.ext rfl]
  exact VariableOrbit.first_unit h (by decide)

theorem correction_unit : IsUnit (correction hZ.toInteger hX.toInteger) :=
  IsUnit.prod_univ_iff.mpr fun i => IsUnit.prod_univ_iff.mpr fun a => (factor hZ hX i a).pow _

theorem product_unit (n : Bool) : IsUnit (product n hZ.toInteger hX.toInteger) :=
  IsUnit.prod_univ_iff.mpr fun i => IsUnit.prod_univ_iff.mpr fun a => (factor hZ hX i a).pow _

def centered : (𝓞 E)ˣ := (product_unit hZ hX true).unit / (product_unit hZ hX false).unit

theorem clear :
    (centered hZ hX:𝓞 E) * product false hZ.toInteger hX.toInteger =
      product true hZ.toInteger hX.toInteger := by
  exact congrArg Units.val (div_mul_cancel (product_unit hZ hX true).unit
    (product_unit hZ hX false).unit)

theorem word_eq :
    word hZ.toInteger hX.toInteger =
      (centered hZ hX:𝓞 E) * correction hZ.toInteger hX.toInteger ^ 29 := by
  apply (product_unit hZ hX false).mul_left_inj.mp
  rw [identity,mul_right_comm (centered hZ hX:𝓞 E),clear]

theorem congruent_one : (hX.toInteger-1)^30 ∣ (centered hZ hX:𝓞 E) - 1 := by
  apply (product_unit hZ hX false).dvd_mul_left.mp
  rw [mul_comm,sub_mul,clear,one_mul]
  exact VariableSplitInterpolation.global_congruence hZ hX

theorem nonpower [IsCyclotomicExtension {203} ℚ E] :
    ¬∃ w : E, algebraMap (𝓞 E) E (centered hZ hX:𝓞 E) = w^29 := by
  rintro ⟨w,hw⟩
  have h := congrArg (algebraMap (𝓞 E) E) (word_eq hZ hX)
  rw [VariableSplitGlobalUnit.map_word,map_mul,map_pow,hw,←mul_pow] at h
  exact VariableSplitGlobalUnit.nonpower hZ hX ⟨_,h⟩

#print axioms identity
#print axioms correction_unit
#print axioms word_eq
#print axioms congruent_one
#print axioms nonpower
end
end Proofs.Beal.VariableSplitCentered
