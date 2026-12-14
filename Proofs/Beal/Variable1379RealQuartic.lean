module

public import Proofs.Beal.Variable1379Field
public import Proofs.Beal.VariableTransfer
import Proofs.Beal.Variable755RealCubic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.Tactic

/-! # The degree-four field containing the tame real quadratic at 197

This field embeds in K with relative degree six. The automorphism
c·j fixes the entire embedded field. If it inverts all classes killed
by seven on K, extension gives trivial seven-torsion downstairs.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379RealQuartic
open NumberField VariableClassAction FractionalIdeal IsCyclotomicExtension.Rat
open Variable1379Field (K E)
open scoped Variable1379Field nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

section Field

abbrev B := CyclotomicField 197 ℚ
scoped instance : IsCyclotomicExtension {197} ℚ B := CyclotomicField.isCyclotomicExtension 197 ℚ
scoped instance : IsAbelianGalois ℚ B := IsCyclotomicExtension.isAbelianGalois {197} ℚ B
def step : (ZMod 197)ˣ := ⟨16,37,by decide,by decide⟩
def σ : Gal(B/ℚ) := (galEquivZMod 197 B).symm step
abbrev base := IntermediateField.fixedField (Subgroup.zpowers σ)
abbrev C := ↥base

theorem mem_base (x : B) : x ∈ base ↔ σ x = x := by
  rw [base,IntermediateField.mem_fixedField_iff,Subgroup.forall_mem_zpowers]
  exact MulAction.mem_fixedBy_zpowers_iff_mem_fixedBy (g:=σ)

theorem σ_pow {x : B} (hx : x^197=1) : σ x = x^16 := by
  rw [galEquivZMod_apply_of_pow_eq 197 B σ hx,σ,MulEquiv.apply_symm_apply]
  rfl

theorem ord : orderOf σ = 49 := by
  rw [← MulEquiv.orderOf_eq (galEquivZMod 197 B) σ,σ,MulEquiv.apply_symm_apply]
  exact orderOf_eq_prime_pow (p := 7) (n := 1)
    (fun eq => (by decide : step.val ^ (7^1) ≠ 1)
      (by rw [← Units.val_pow_eq_pow_val, eq, Units.val_one]))
    (by apply Units.ext; rw [Units.val_pow_eq_pow_val,Units.val_one]; decide)

theorem degree : Module.finrank C B = 49 :=
  (IntermediateField.finrank_fixedField_eq_card (Subgroup.zpowers σ)).trans
    ((Nat.card_zpowers _).trans ord)

theorem four : Module.finrank ℚ C = 4 := by
  have h := Module.finrank_mul_finrank ℚ C B
  rw [degree,IsCyclotomicExtension.Rat.finrank 197 B,Nat.totient_prime (by decide)] at h
  omega

def τ : Gal(B/C) :=
  IntermediateField.subgroupEquivAlgEquiv (Subgroup.zpowers σ) ⟨σ,Subgroup.mem_zpowers _⟩

theorem τ_pow {x : B} (hx : x^197=1) : τ x = x^16 := σ_pow hx

theorem gen (δ : Gal(B/C)) : δ ∈ Subgroup.zpowers τ := by
  let H := Subgroup.zpowers σ
  let φ := IntermediateField.subgroupEquivAlgEquiv H
  let t : H := ⟨σ,Subgroup.mem_zpowers _⟩
  obtain ⟨u,rfl⟩ := φ.surjective δ
  obtain ⟨n,hn⟩ := u.property
  have eq : t^n = u := Subtype.ext hn
  exact ⟨n,(map_zpow φ t n).symm.trans (congrArg φ eq)⟩

abbrev ζ := IsCyclotomicExtension.zeta 197 ℚ B
theorem prim : IsPrimitiveRoot ζ 197 := IsCyclotomicExtension.zeta_spec 197 ℚ B

def inc : B →+* E :=
  VariableAwayFields.embed E prim (VariableAwayFields.z_primitive E Variable1379Field.h)

theorem equivariant (x : B) : Variable1379Field.σ (inc x) = inc (σ x) := by
  have eq : (Variable1379Field.σ.toRingHom.comp inc).toRatAlgHom =
      (inc.comp σ.toRingHom).toRatAlgHom := by
    apply (prim.powerBasis ℚ).algHom_ext
    rw [prim.powerBasis_gen ℚ]
    change Variable1379Field.σ (inc ζ) = inc (σ ζ)
    have he : inc ζ ^ 197 = 1 := by rw [←map_pow,prim.pow_eq_one,map_one]
    have hg : inc ζ ^ 1379 = 1 := by
      change inc ζ ^ (197 * 7) = 1
      rw [pow_mul,he,one_pow]
    rw [Variable1379Field.σ_pow hg,σ_pow prim.pow_eq_one,map_pow]
    exact pow_eq_pow_of_modEq (by decide : 1198 ≡ 16 [MOD 197]) he
  exact DFunLike.congr_fun eq x

def embed : C →+* K where
  toFun x := ⟨inc x, (Variable1379Field.mem_base _).mpr (by
    rw [equivariant,(mem_base _).mp x.property])⟩
  map_one' := Subtype.ext (map_one inc)
  map_zero' := Subtype.ext (map_zero inc)
  map_add' x y := Subtype.ext (map_add inc _ _)
  map_mul' x y := Subtype.ext (map_mul inc _ _)


end Field

local instance cm : IsCMField E :=
  IsCyclotomicExtension.Rat.isCMField E (S := {1379}) ⟨1379,rfl,by decide⟩

private theorem fixed_inc (x : B) :
    IsCMField.complexConj E (Variable1379Field.J (inc x)) = inc x := by
  let f := (IsCMField.complexConj E).toRingHom.comp Variable1379Field.J.toRingHom
  have eq : (f.comp inc).toRatAlgHom = inc.toRatAlgHom := by
    apply (prim.powerBasis ℚ).algHom_ext
    rw [prim.powerBasis_gen ℚ]
    change IsCMField.complexConj E (Variable1379Field.J (inc ζ)) = inc ζ
    rw [inc,VariableAwayFields.embed_root]
    have hz := VariableAwayFields.z_primitive E Variable1379Field.h
    rw [VariableAwayFields.j_z E Variable1379Field.h hz.pow_eq_one,map_inv₀]
    have inverted : IsCMField.complexConj E (VariableAwayFields.z E Variable1379Field.h) =
        (VariableAwayFields.z E Variable1379Field.h)⁻¹ := by
      let φ : E →+* ℂ := Classical.choice (inferInstance : Nonempty _)
      apply φ.injective
      rw [map_inv₀, IsCMField.complexEmbedding_complexConj]
      apply (Complex.inv_eq_conj _).symm
      exact Complex.norm_eq_one_of_pow_eq_one (by rw [←map_pow,hz.pow_eq_one,map_one])
        (by decide : 197 ≠ 0)
    rw [inverted,inv_inv]
  exact DFunLike.congr_fun eq x

theorem quartic (s : K ≃+* K)
    (fix : ∀ x : K, IsCMField.complexConj E (Variable1379Field.J (x:E)) = (x:E) → s x = x)
    (inv : ∀ x : ClassGroup (𝓞 K), x^7=1 → action K s x = x⁻¹) :
    Nat.Coprime 7 (classNumber C) := by
  let _ : Algebra C K := embed.toAlgebra
  let _ : IsScalarTower ℚ C K := IsScalarTower.of_algebraMap_eq fun x => by
    simp only [eq_ratCast,map_ratCast]
  let _ : FiniteDimensional C K := Module.Finite.of_restrictScalars_finite ℚ C _
  have h := Module.finrank_mul_finrank ℚ C K
  rw [four,Variable1379Field.degree] at h
  have cop : Nat.Coprime 7 (Module.finrank C K) := by rw [show Module.finrank C K = 6 by omega]; decide
  apply (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr
  intro hd
  have hcard : 7 ∣ Nat.card (ClassGroup (𝓞 C)) := by rw [Nat.card_eq_fintype_card]; exact hd
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 7 hcard
  have he : x^7 = 1 := hx ▸ pow_orderOf_eq_one x
  let y := ClassGroup.extendedHom (𝓞 C) (𝓞 K) x
  have eq : y^7 = 1 := by unfold y; rw [←map_pow,he,map_one]
  have fy : action K s y = y := Variable755RealCubic.fixed_classes s (fun a : C => fix _ (fixed_inc a)) x
  have sq : y^2 = 1 := by
    have e := fy.symm.trans (inv y eq)
    rw [pow_two]
    exact (congrArg (· * y) e).trans (inv_mul_cancel y)
  have one : y = 1 := by
    rw [←orderOf_eq_one_iff,←Nat.dvd_one,←(show Nat.gcd 7 2=1 by decide)]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one eq) (orderOf_dvd_of_pow_eq_one sq)
  rw [VariableTransfer.trivial_of_extension cop he one,orderOf_one] at hx
  exact (by decide : (1:ℕ) ≠ 7) hx

#print axioms four
#print axioms quartic
end
end Proofs.Beal.Variable1379RealQuartic
