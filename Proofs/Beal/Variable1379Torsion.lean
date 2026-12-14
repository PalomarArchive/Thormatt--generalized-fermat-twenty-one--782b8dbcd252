module

public import Proofs.Beal.Variable1379Field
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.Tactic

/-! # Seventh-power symbols of unit ratios at 44129

In the ambient field the quotient of a unit and its complex conjugate
has order dividing 2758. Raising to 6304 therefore gives a power of the
same seventh root in both residue tests.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Torsion

open NumberField Variable1379Field
open scoped Variable1379Field
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

local instance cm : IsCMField E :=
  IsCyclotomicExtension.Rat.isCMField E (S := {1379}) ⟨1379,rfl,by decide⟩

def c : 𝓞 E ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv (IsCMField.complexConj E).toRingEquiv

theorem c_prim : c prim.toInteger = prim.toInteger^1378 := by
  apply RingOfIntegers.coe_injective
  rw [map_pow]
  change IsCMField.complexConj E ζ = ζ^1378
  have eq : IsCMField.complexConj E ζ = ζ⁻¹ := by
    let φ : E →+* ℂ := Classical.choice (inferInstance : Nonempty _)
    apply φ.injective
    rw [map_inv₀, IsCMField.complexEmbedding_complexConj]
    apply (Complex.inv_eq_conj _).symm
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,prim.pow_eq_one,map_one])
      (by decide : 1379 ≠ 0)
  rw [eq]
  exact inv_eq_of_mul_eq_one_right (by rw [←pow_succ',prim.pow_eq_one])

theorem ratio (e : (𝓞 K)ˣ) :
    ∃ k : ℕ, (algebraMap (𝓞 K) (𝓞 E) (e:𝓞 K))^6304 =
      (prim.toInteger^197)^k * (c (algebraMap (𝓞 K) (𝓞 E) (e:𝓞 K)))^6304 := by
  let u := Units.map (algebraMap (𝓞 K) (𝓞 E)).toMonoidHom e
  let v := IsCMField.unitsComplexConj E u
  let w := IsCMField.unitsMulComplexConjInv E u
  have order : NumberField.Units.torsionOrder E = 2758 :=
    (IsCyclotomicExtension.Rat.torsionOrder_eq (n := 1379) (K := E)).trans (by decide)
  have hw : w ^ 2758 = 1 := by rw [← order]; exact pow_card_eq_one'
  have pow : ((u * v⁻¹)^6304 : (𝓞 E)ˣ)^7 = 1 := by
    rw [←pow_mul]
    have hh : w ^ (2758*16) = 1 := by rw [pow_mul,hw,one_pow]
    exact congrArg Subtype.val hh
  have hroot : IsPrimitiveRoot (prim.toInteger^197) 7 :=
    prim.toInteger_isPrimitiveRoot.pow (by decide) rfl
  obtain ⟨k, _, hk⟩ := hroot.eq_pow_of_pow_eq_one
    (show (((u * v⁻¹)^6304 : (𝓞 E)ˣ) : 𝓞 E)^7 = 1 by rw [← Units.val_pow_eq_pow_val,pow,Units.val_one])
  refine ⟨k,?_⟩
  rw [hk]
  change ((u : 𝓞 E)^6304) = _ * (v : 𝓞 E)^6304
  rw [←Units.val_pow_eq_pow_val,←Units.val_pow_eq_pow_val,←Units.val_mul,←mul_pow,
    mul_assoc,inv_mul_cancel,mul_one]

#print axioms c_prim
#print axioms ratio

end
end Proofs.Beal.Variable1379Torsion
