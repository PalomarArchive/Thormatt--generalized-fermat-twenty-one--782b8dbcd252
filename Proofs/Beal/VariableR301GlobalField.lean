module

public import Proofs.Beal.VariableR301Admissible
public import Proofs.Beal.VariableAwayAssembly
import Mathlib.Tactic

/-! # The global field, rotation and tame generator at conductor 301 -/

@[expose] public section
namespace Proofs.Beal.VariableR301GlobalField
open NumberField IsCyclotomicExtension.Rat VariableOrbitUnits
open VariableR301Admissible (z ξ hz hξ)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 43) := ⟨by decide⟩
scoped instance : Fact (Odd 43) := ⟨by decide⟩
scoped instance : IsCyclotomicExtension {7*43} ℚ (E 301) :=
  CyclotomicField.isCyclotomicExtension 301 ℚ

theorem h : VariableAwayFields.Range 7 43 := ⟨by decide,by decide⟩
theorem odd : Odd 43 := by decide
abbrev k := VariableAwayFields.k (E 301) h
abbrev r : k := VariableAwayFields.r (E 301) h

def tameGal : Gal(E 301/ℚ) :=
  (galEquivZMod 301 (E 301)).symm ⟨218,29,by decide,by decide⟩

def signGal : Gal(E 301/ℚ) :=
  (galEquivZMod 301 (E 301)).symm ⟨216,216,by decide,by decide⟩

abbrev σ : E 301 ≃+* E 301 := tameGal.toRingEquiv
abbrev j : E 301 ≃+* E 301 := signGal.toRingEquiv

local notation "i" => algebraMap k (E 301)

theorem hr : IsPrimitiveRoot r 43 := VariableAwayFields.primitive (E 301) h
theorem root : i r = ξ := rfl
theorem cop : (Module.finrank k (E 301)).Coprime 43 :=
  VariableAwayFields.degree_coprime (E 301) h odd

theorem hs : σ (generator 301) = generator 301 ^ 218 := by
  change tameGal (generator 301)=_
  rw [galEquivZMod_apply_of_pow_eq 301 (E 301) _ (generator_primitive 301).pow_eq_one,
    tameGal,MulEquiv.apply_symm_apply]
  rfl

theorem hj : j (generator 301) = generator 301 ^ 216 := by
  change signGal (generator 301)=_
  rw [galEquivZMod_apply_of_pow_eq 301 (E 301) _ (generator_primitive 301).pow_eq_one,
    signGal,MulEquiv.apply_symm_apply]
  rfl

theorem tame_z : σ z = z := by
  rw [VariableR301Admissible.z,map_pow,hs,←pow_mul]
  exact pow_eq_pow_of_modEq (by decide : 218*43 ≡ 43 [MOD 301]) (generator_primitive 301).pow_eq_one

theorem tame_ξ : σ ξ = ξ^3 := by
  rw [VariableR301Admissible.ξ,map_pow,hs,←pow_mul,←pow_mul]
  exact pow_eq_pow_of_modEq (by decide : 218*7 ≡ 7*3 [MOD 301]) (generator_primitive 301).pow_eq_one

theorem action_j (x : E 301) : j x = VariableAwayFields.j (E 301) h x := by
  have prim := VariableAwayFields.product_primitive (E 301) h hz hξ
  have eq : j.toRingHom.toRatAlgHom =
      (VariableAwayFields.j (E 301) h).toRingHom.toRatAlgHom := by
    apply (prim.powerBasis ℚ).algHom_ext
    rw [prim.powerBasis_gen ℚ]
    change j (z*ξ)=VariableAwayFields.j (E 301) h (z*ξ)
    rw [map_mul,map_mul,VariableR301Admissible.jz hj,VariableR301Admissible.fix hj,
      VariableAwayFields.j_z (E 301) h hz.pow_eq_one,VariableAwayFields.j_xi (E 301) h hξ.pow_eq_one]
  exact DFunLike.congr_fun eq x

theorem fix (x : k) : j (i x) = i x :=
  (action_j _).trans (VariableAwayFields.fixed (E 301) h x)

theorem ji : j.toRingHom.comp i = i := RingHom.ext fix

theorem commute (x : E 301) : j (σ x) = σ (j x) := by
  have eq : signGal*tameGal=tameGal*signGal := by
    apply (galEquivZMod 301 (E 301)).injective
    rw [map_mul,map_mul,mul_comm]
  exact DFunLike.congr_fun eq x

def δ : k →+* k :=
  (σ.toRingHom.comp i).codRestrict (VariableAwayFields.fixedField (E 301) h) (by
    intro x
    apply (VariableAwayFields.mem_fixed (E 301) h _).mpr
    change VariableAwayFields.j (E 301) h (σ (i x)) = σ (i x)
    rw [←action_j,commute,fix])

theorem square : σ.toRingHom.comp i = (i).comp δ := rfl
theorem apply_δ (x : k) : i (δ x) = σ (i x) := rfl
theorem δ_r : δ r = r^3 := by
  apply (i).injective
  rw [apply_δ,map_pow,root,tame_ξ]

#print axioms hs
#print axioms hj
#print axioms hr
#print axioms fix
#print axioms δ_r

end
end Proofs.Beal.VariableR301GlobalField
