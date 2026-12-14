module

public import Proofs.Beal.VariableSplitInvisible
public import Proofs.Beal.VariableOrbit
import Mathlib.Tactic

/-! # A nontrivial global unit class for conductor 203

Each factor in the product is a cyclotomic unit of composite conductor.
Reduction at a place above 463 sends the product to the element computed
in VariableSplitInvisible. A 29th root in the full cyclotomic field
would be integral and would give a 29th root after reduction.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitGlobalUnit
open NumberField Polynomial VariableSplitAuxiliary
open VariableSplitInvisible (weight)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def word {R : Type*} [CommRing R] (Z X : R) : R :=
  ∏ i : Fin 6, ∏ a : Fin 28,
    (1 - Z^(i.val+1) * X^(a.val+1)) ^ weight (i.val+1) (a.val+1)

theorem map_word {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (Z X : R) :
    f (word Z X) = word (f Z) (f X) := by
  simp only [word,map_prod,map_pow,map_mul,map_sub,map_one]

variable {E : Type*} [Field E] [NumberField E]
variable {Z X : E} (hZ : IsPrimitiveRoot Z 7) (hX : IsPrimitiveRoot X 29)

theorem unit : IsUnit (word hZ.toInteger hX.toInteger) := by
  unfold word
  refine IsUnit.prod_univ_iff.mpr fun i => IsUnit.prod_univ_iff.mpr fun a => ?_
  have hi : (i.val+1).Coprime 7 := (show ∀ n : Fin 6, (n.val+1).Coprime 7 by decide) i
  have ha : (a.val+1).Coprime 29 := (show ∀ n : Fin 28, (n.val+1).Coprime 29 by decide) a
  have h := VariableOrbit.primitive_product (hZ.pow_of_coprime _ hi)
    (hX.pow_of_coprime _ ha) (by decide)
  have he : h.toInteger = hZ.toInteger^(i.val+1) * hX.toInteger^(a.val+1) :=
    RingOfIntegers.ext rfl
  rw [←he]
  exact (VariableOrbit.first_unit h (by decide)).pow _

private theorem split {R : Type*} [CommMonoid R] {u v : R} (hu : u^7 = 1) (hv : v^29 = 1) :
    (u*v^25)^29 = u ∧ (u*v^25)^7 = v := by
  constructor
  · rw [mul_pow,pow_right_comm v,hv,one_pow,mul_one,show 29=7*4+1 by decide,
      pow_succ,pow_mul,hu,one_pow,one_mul]
  · rw [mul_pow,hu,one_mul,←pow_mul,show 25*7=29*6+1 by decide,
      pow_succ,pow_mul,hv,one_pow,one_mul]

variable [IsCyclotomicExtension {203} ℚ E]

set_option backward.isDefEq.respectTransparency false in
theorem place :
    ∃ f : 𝓞 E →+* A, f hZ.toInteger = algebraMap F A z ∧ f hX.toInteger = xi := by
  let b := algebraMap F A z
  have hb : IsPrimitiveRoot b 7 := z_prim.map_of_injective (algebraMap F A).injective
  have h := VariableOrbit.primitive_product hZ (hX.pow_of_coprime 25 (by decide)) (by decide)
  have hr : IsPrimitiveRoot (b*xi^25) 203 :=
    VariableOrbit.primitive_product hb (xi_prim.pow_of_coprime 25 (by decide)) (by decide)
  let f : 𝓞 E →ₐ[ℤ] A := h.integralPowerBasis.lift (b*xi^25) (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen,←minpoly.algebraMap_eq
      (show Function.Injective (algebraMap (𝓞 E) E) from RingOfIntegers.coe_injective)]
    change aeval (b*xi^25) (minpoly ℤ (Z*X^25)) = 0
    rw [←show cyclotomic 203 ℤ = minpoly ℤ (Z*X^25) from cyclotomic_eq_minpoly h (by decide),
      aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact hr.isRoot_cyclotomic (by decide))
  have gen : f h.toInteger = b*xi^25 := by
    rw [←h.integralPowerBasis_gen]
    exact PowerBasis.lift_gen ..
  have hw : h.toInteger = hZ.toInteger * hX.toInteger^25 := RingOfIntegers.ext rfl
  rw [hw] at gen
  have h₁ := split hZ.toInteger_isPrimitiveRoot.pow_eq_one hX.toInteger_isPrimitiveRoot.pow_eq_one
  have h₂ := split hb.pow_eq_one xi_prim.pow_eq_one
  refine ⟨f.toRingHom,?_,?_⟩
  · change f _ = b
    rw [←h₁.1,map_pow,gen,h₂.1]
  · change f _ = xi
    rw [←h₁.2,map_pow,gen,h₂.2]

theorem reduce :
    ∃ f : 𝓞 E →+* A, f (word hZ.toInteger hX.toInteger) = VariableSplitInvisible.T := by
  obtain ⟨f,h₁,h₂⟩ := place hZ hX
  exact ⟨f,by rw [map_word,h₁,h₂]; rfl⟩

include hZ hX in
theorem nonpower : ¬ ∃ w : E, word Z X = w^29 := by
  rintro ⟨w,hw⟩
  have ew : algebraMap (𝓞 E) E (word hZ.toInteger hX.toInteger) = w^29 := by
    rw [map_word]
    exact hw
  have int : IsIntegral ℤ w := IsIntegral.of_pow (by decide : 0 < 29)
    (ew ▸ (word hZ.toInteger hX.toInteger).property)
  let W : 𝓞 E := ⟨w,int⟩
  have he : word hZ.toInteger hX.toInteger = W^29 := RingOfIntegers.ext ew
  obtain ⟨f,hf⟩ := reduce hZ hX
  exact VariableSplitInvisible.nonpower ⟨f W,by rw [←hf,he,map_pow]⟩

theorem generator {η : E} (h : IsPrimitiveRoot η 203) :
    ¬ ∃ w : E, word (η^29) (η^7) = w^29 :=
  nonpower (h.pow (by decide) rfl) (h.pow (by decide) rfl)

#print axioms unit
#print axioms place
#print axioms reduce
#print axioms nonpower
#print axioms generator
end
end Proofs.Beal.VariableSplitGlobalUnit
