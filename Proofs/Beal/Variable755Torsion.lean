module

public import Proofs.Beal.Variable755Norm
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.Tactic

/-! # Fifth-power symbols of unit ratios at 1511

In the ambient field the quotient of a unit and its complex conjugate
has order dividing 1510. Raising to 302 therefore gives a power of the
same fifth root in all three residue tests.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Torsion

open NumberField Variable755Field
open scoped Variable755Field
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

local instance cm : IsCMField E :=
  IsCyclotomicExtension.Rat.isCMField E (S := {755}) ⟨755,rfl,by decide⟩

def c : 𝓞 E ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv (IsCMField.complexConj E).toRingEquiv

theorem c_prim : c prim.toInteger = prim.toInteger^754 := by
  apply RingOfIntegers.coe_injective
  rw [map_pow]
  change IsCMField.complexConj E ζ = ζ^754
  have eq : IsCMField.complexConj E ζ = ζ⁻¹ := by
    let φ : E →+* ℂ := Classical.choice (inferInstance : Nonempty _)
    apply φ.injective
    rw [map_inv₀, IsCMField.complexEmbedding_complexConj]
    apply (Complex.inv_eq_conj _).symm
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,prim.pow_eq_one,map_one])
      (by decide : 755 ≠ 0)
  rw [eq]
  exact inv_eq_of_mul_eq_one_right (by rw [←pow_succ',prim.pow_eq_one])

theorem ratio (e : (𝓞 K)ˣ) :
    ∃ k : ℕ, (algebraMap (𝓞 K) (𝓞 E) (e:𝓞 K))^302 =
      (prim.toInteger^151)^k * (c (algebraMap (𝓞 K) (𝓞 E) (e:𝓞 K)))^302 := by
  let u := Variable755Norm.liftUnit e
  let v := IsCMField.unitsComplexConj E u
  let w := IsCMField.unitsMulComplexConjInv E u
  have order : NumberField.Units.torsionOrder E = 1510 :=
    (IsCyclotomicExtension.Rat.torsionOrder_eq (n := 755) (K := E)).trans (by decide)
  have hw : w ^ 1510 = 1 := by rw [← order]; exact pow_card_eq_one'
  have pow : ((u * v⁻¹)^302 : (𝓞 E)ˣ)^5 = 1 := by
    rw [←pow_mul]
    exact congrArg Subtype.val hw
  have hroot : IsPrimitiveRoot (prim.toInteger^151) 5 :=
    Variable755Norm.primitive.pow (by decide) rfl
  obtain ⟨k, _, hk⟩ := hroot.eq_pow_of_pow_eq_one
    (show (((u * v⁻¹)^302 : (𝓞 E)ˣ) : 𝓞 E)^5 = 1 by rw [← Units.val_pow_eq_pow_val,pow,Units.val_one])
  refine ⟨k,?_⟩
  rw [hk]
  change ((u : 𝓞 E)^302) = _ * (v : 𝓞 E)^302
  rw [←Units.val_pow_eq_pow_val,←Units.val_pow_eq_pow_val,←Units.val_mul,←mul_pow,
    mul_assoc,inv_mul_cancel,mul_one]

#print axioms c_prim
#print axioms ratio

end
end Proofs.Beal.Variable755Torsion
