module

public import Proofs.Beal.VariableSplitGlobalField
public import Proofs.Beal.VariableSplitDepthSeven
import Mathlib.Tactic

/-! # The images of the order 203 generator at the six residue choices -/

@[expose] public section
namespace Proofs.Beal.VariableSplitWittGenerator
open Polynomial NumberField VariableR203OrbitUnits VariableR203Kernel VariableSplitUnitAction
open VariableAmbient (T Z)
open scoped VariableAmbient VariableWitt
open VariableAwayAssembly
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open VariableSplitGlobalField
variable {M : Type*} [Field M] [Finite M] [CharP M 29] (i : F →+* M)

theorem split : z * ξ^25 = generator := by
  rw [z,ξ,←pow_mul,←pow_add,show 29+7*25=203+1 by decide,pow_succ,
    generator_primitive.pow_eq_one,one_mul]

theorem at_root {w : M} (hw : IsPrimitiveRoot w 7) :
    f E h hw generator = Z 29 w * (VariableAmbient.ξ 29 M)^25 := by
  have ez : f E h hw z = Z 29 w := f_z E h hw
  have ex : f E h hw ξ = VariableAmbient.ξ 29 M := f_xi E h hw
  rw [←split,map_mul,ez,map_pow _ ξ 25,ex]

theorem ext {w : M} (hw : IsPrimitiveRoot w 7) (t : E →+* T 29 M)
    (ez : t z = Z 29 w) (ex : t ξ = VariableAmbient.ξ 29 M) :
    ∀ y, t y = f E h hw y := by
  have he : t.toRatAlgHom = (f E h hw).toRatAlgHom := by
    apply (generator_primitive.powerBasis ℚ).algHom_ext
    rw [generator_primitive.powerBasis_gen ℚ]
    change t generator = f E h hw generator
    rw [at_root,←split,map_mul,ez,map_pow _ ξ 25,ex]
  exact fun y => DFunLike.congr_fun he y

theorem all_roots (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 6) : IsPrimitiveRoot ((7:F)^a) 7 :=
  VariableSplitDepthSeven.prim.pow_of_coprime a
    (by interval_cases a <;> decide)

theorem image (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 6) :
    f E h ((all_roots a ha hb).map_of_injective i.injective) generator =
      Z 29 ((7:M)^a) * (VariableAmbient.ξ 29 M)^25 := by
  rw [at_root,map_pow,map_ofNat]

#print axioms ext
#print axioms image

end
end Proofs.Beal.VariableSplitWittGenerator
