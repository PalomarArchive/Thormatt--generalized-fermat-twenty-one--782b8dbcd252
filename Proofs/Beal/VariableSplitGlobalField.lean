module

public import Proofs.Beal.VariableSplitUnitAction
public import Proofs.Beal.VariableAwayAssembly
public import Proofs.Beal.VariableSplitWittTame
import Mathlib.Tactic

/-! # Common field, rotation and tame action at conductor 203 -/

@[expose] public section
namespace Proofs.Beal.VariableSplitGlobalField
open NumberField VariableR203OrbitUnits VariableR203Kernel VariableSplitUnitAction
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 6500

scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 29) := ⟨by decide⟩
scoped instance : Fact (Odd 29) := ⟨by decide⟩
scoped instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ
scoped instance : IsCyclotomicExtension {7*29} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

theorem h : VariableAwayFields.Range 7 29 := ⟨by decide,by decide⟩
theorem odd : Odd 29 := by decide
abbrev k := VariableAwayFields.k E h
abbrev r : k := VariableAwayFields.r E h
abbrev σ : E ≃+* E := (b s).toRingEquiv
abbrev j : E ≃+* E := (b jIndex).toRingEquiv

local notation "i" => algebraMap k E

theorem hr : IsPrimitiveRoot r 29 := VariableAwayFields.primitive E h
theorem root : i r = ξ := rfl
theorem cop : (Module.finrank k E).Coprime 29 := VariableAwayFields.degree_coprime E h odd
theorem hs : σ generator = generator^176 := by
  rw [σ,b_s]
  exact VariableSplitLiftWeights.hσ
theorem hj : j generator = generator^146 := by
  rw [j,b_j]
  exact VariableSplitLiftWeights.hj

theorem tame_z : σ z = z := by
  change b s z = _
  rw [b_z,ite_eq_left (by decide)]
theorem tame_ξ : σ ξ = ξ^2 := b_ξ s

theorem action_j (x : E) : j x = VariableAwayFields.j E h x := by
  have prim := VariableAwayFields.product_primitive E h hz hξ
  have e : j.toRingHom.toRatAlgHom = (VariableAwayFields.j E h).toRingHom.toRatAlgHom := by
    apply (prim.powerBasis ℚ).algHom_ext
    rw [prim.powerBasis_gen ℚ]
    change b jIndex (z*ξ) = VariableAwayFields.j E h (z*ξ)
    rw [map_mul,map_mul,b_z,b_ξ,VariableAwayFields.j_z E h hz.pow_eq_one,
      VariableAwayFields.j_xi E h hξ.pow_eq_one,ite_eq_right (by decide)]
    exact congrArg (z⁻¹ * ·) (pow_one ξ)
  exact DFunLike.congr_fun e x

theorem fix (x : k) : b jIndex (i x) = i x :=
  (action_j _).trans (VariableAwayFields.fixed E h x)

theorem ji : j.toRingHom.comp i = i := RingHom.ext fix

theorem commute (x : E) : j (σ x) = σ (j x) := by
  have eq : b jIndex * b s = b s * b jIndex := by rw [←map_mul,←map_mul,mul_comm]
  exact DFunLike.congr_fun eq x

def δ : k →+* k :=
  (σ.toRingHom.comp i).codRestrict (VariableAwayFields.fixedField E h) (by
    intro x
    apply (VariableAwayFields.mem_fixed E h _).mpr
    change VariableAwayFields.j E h (σ (i x)) = σ (i x)
    rw [←action_j,commute,show j (i x) = i x from fix x])

theorem square : σ.toRingHom.comp i = (i).comp δ := rfl
theorem apply_δ (x : k) : i (δ x) = σ (i x) := rfl
theorem δ_r : δ r = r^2 := by
  apply (i).injective
  rw [apply_δ,map_pow,root,tame_ξ]

open scoped VariableAmbient VariableWitt
variable {M : Type*} [Field M] [Finite M] [CharP M 29] {w : M}

theorem compat (hw : IsPrimitiveRoot w 7) (x : E) :
    VariableAwayAssembly.f E h hw (σ x) =
      VariableSplitWittTame.tame M (VariableAwayAssembly.f E h hw x) := by
  let f := VariableAwayAssembly.f E h hw
  let t := VariableSplitWittTame.tame M
  have prim := VariableAwayFields.product_primitive E h hz hξ
  have eq : (f.comp σ.toRingHom).toRatAlgHom = (t.toRingHom.comp f).toRatAlgHom := by
    apply (prim.powerBasis ℚ).algHom_ext
    rw [prim.powerBasis_gen ℚ]
    change f (σ (z*ξ)) = t (f (z*ξ))
    have fz : f z = VariableAmbient.Z 29 w := VariableAwayAssembly.f_z E h hw
    have fr : f ξ = VariableAmbient.ξ 29 M := VariableAwayAssembly.f_xi E h hw
    rw [map_mul σ,tame_z,tame_ξ,map_mul,map_mul,map_mul,map_pow f ξ 2,fz,fr]
    exact congrArg₂ (· * ·) (VariableSplitWittTame.fixed _).symm
      (VariableSplitWittTame.root M).symm
  exact DFunLike.congr_fun eq x

#print axioms hr
#print axioms fix
#print axioms δ_r
#print axioms compat
end
end Proofs.Beal.VariableSplitGlobalField
