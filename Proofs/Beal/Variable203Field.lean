module

public import Proofs.Beal.VariableConductorGenerator
public import Proofs.Beal.VariableConductorIdeals
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.Tactic

/-! # The tame cyclotomic field at 203

The class 190 is 16 modulo 29 and 1 modulo 7. Its order is seven.
Its fixed field has degree 24, and the corresponding characters are
exactly those taking value 1 at 190.
-/

@[expose] public section
namespace Proofs.Beal.Variable203Field

open NumberField VariableAwayFields IsCyclotomicExtension.Rat
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

scoped instance : Fact (Nat.Prime 29) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev E := CyclotomicField 203 ℚ
scoped instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ
scoped instance : IsCyclotomicExtension {29*7} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ
scoped instance : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {203} ℚ E

theorem h : Range 29 7 := ⟨by decide, by decide⟩
abbrev J := VariableAwayFields.j E h

abbrev ζ := IsCyclotomicExtension.zeta 203 ℚ E
theorem prim : IsPrimitiveRoot ζ 203 := IsCyclotomicExtension.zeta_spec 203 ℚ E

def step : (ZMod 203)ˣ := ⟨190, 78, by decide, by decide⟩
def σ : Gal(E/ℚ) := (galEquivZMod 203 E).symm step

theorem σ_pow {x : E} (hx : x ^ 203 = 1) : σ x = x ^ 190 := by
  rw [galEquivZMod_apply_of_pow_eq 203 E σ hx, σ, MulEquiv.apply_symm_apply]
  rfl

theorem σ_order : orderOf σ = 7 := by
  apply orderOf_eq_prime_iff.mpr
  constructor
  · apply (galEquivZMod 203 E).injective
    rw [map_pow, map_one, σ, MulEquiv.apply_symm_apply]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; decide)
  · intro eq
    have he : step = 1 := (galEquivZMod 203 E).symm.injective (eq.trans (map_one _).symm)
    exact (by decide : step.val ≠ 1) (congrArg Units.val he)

abbrev base := IntermediateField.fixedField (Subgroup.zpowers σ)
abbrev K := ↥base

theorem mem_base (x : E) : x ∈ base ↔ σ x = x := by
  rw [base, IntermediateField.mem_fixedField_iff, Subgroup.forall_mem_zpowers]
  exact MulAction.mem_fixedBy_zpowers_iff_mem_fixedBy (g:=σ)

theorem degq : Module.finrank K E = 7 :=
  (IntermediateField.finrank_fixedField_eq_card (Subgroup.zpowers σ)).trans
    ((Nat.card_zpowers _).trans σ_order)

theorem degree : Module.finrank ℚ K = 24 := by
  have d := Module.finrank_mul_finrank ℚ K E
  rw [degq, IsCyclotomicExtension.Rat.finrank 203 E, show Nat.totient 203 = 168 by decide] at d
  omega

def τ : E ≃ₐ[K] E :=
  IntermediateField.subgroupEquivAlgEquiv (Subgroup.zpowers σ) ⟨σ,Subgroup.mem_zpowers _⟩

theorem τ_pow {x : E} (hx : x ^ 203 = 1) : τ x = x ^ 190 := σ_pow hx

theorem gen (ρ : Gal(E/K)) : ρ ∈ Subgroup.zpowers τ := by
  let H := Subgroup.zpowers σ
  let φ := IntermediateField.subgroupEquivAlgEquiv H
  let t : H := ⟨σ,Subgroup.mem_zpowers _⟩
  obtain ⟨u,rfl⟩ := φ.surjective ρ
  obtain ⟨n,hn⟩ := u.property
  have eq : t^n = u := Subtype.ext hn
  exact ⟨n,(map_zpow φ t n).symm.trans (congrArg φ eq)⟩

theorem period : τ^7 = 1 := by
  have card : Nat.card Gal(E/K) = 7 := by rw [IsGalois.card_aut_eq_finrank,degq]
  have eq : τ ^ Nat.card Gal(E/K) = 1 := pow_card_eq_one'
  rwa [card] at eq

theorem τ_comm : τ.toRingEquiv * J = J * τ.toRingEquiv := by
  have eq : σ * sigma E h = sigma E h * σ := by
    apply (galEquivZMod 203 E).injective
    rw [map_mul,map_mul]
    exact mul_comm _ _
  exact congrArg AlgEquiv.toRingEquiv eq

theorem xi_mem : xi E h ∈ base := by
  apply (mem_base _).mpr
  have eq := (xi_primitive E h).pow_eq_one
  rw [σ_pow (by change xi E h ^ (7*29) = 1; rw [pow_mul, eq, one_pow]),
    pow_eq_pow_of_modEq (by decide : 190 ≡ 1 [MOD 7]) eq, pow_one]

def smallRoot : K := ⟨xi E h, xi_mem⟩
theorem smallPrimitive : IsPrimitiveRoot smallRoot 7 :=
  IsPrimitiveRoot.of_map_of_injective (f:=algebraMap K E) (xi_primitive E h)
    (algebraMap K E).injective

scoped instance : IsTotallyComplex K := by
  let t := IntermediateField.adjoin ℚ ({smallRoot} : Set K)
  let _ : IsCyclotomicExtension {7} ℚ t :=
    smallPrimitive.intermediateField_adjoin_isCyclotomicExtension ℚ
  let _ : IsTotallyComplex t :=
    IsCyclotomicExtension.Rat.isTotallyComplex t (by decide : 2 < 7)
  exact isTotallyComplex_of_algebra t K

theorem sep (ρ : Gal(E/K)) (fixed : ρ (z E h) = z E h) : ρ = 1 := by
  have ne : ζ ≠ 0 := prim.ne_zero (by decide)
  have fx : ρ (xi E h) = xi E h := ρ.commutes smallRoot
  have he : ρ ζ / ζ = 1 := by
    rw [←orderOf_eq_one_iff,←Nat.dvd_one,←(show Nat.gcd 29 7 = 1 by decide)]
    apply Nat.dvd_gcd
    · apply orderOf_dvd_of_pow_eq_one
      rw [div_pow,←map_pow,show ρ (ζ^29) = ζ^29 from fx,div_self (pow_ne_zero _ ne)]
    · apply orderOf_dvd_of_pow_eq_one
      rw [div_pow,←map_pow,show ρ (ζ^7) = ζ^7 from fixed,div_self (pow_ne_zero _ ne)]
  have eq : (ρ.restrictScalars ℚ).toAlgHom = (1 : Gal(E/ℚ)).toAlgHom := by
    apply (prim.powerBasis ℚ).algHom_ext
    rw [prim.powerBasis_gen ℚ]
    exact (div_eq_one_iff_eq ne).mp he
  exact AlgEquiv.ext (fun x => DFunLike.congr_fun eq x)

theorem no_inverted (norms : VariableConductorAmbiguous.UnitNorms K E J)
    (classes : Nat.Coprime 7 (classNumber K)) : VariableDetection.NoInvertedClasses 7 J := by
  have hz := z_primitive E h
  have hξ := xi_primitive E h
  have power : hz.toInteger ^ 29 = 1 := Subtype.ext hz.pow_eq_one
  have inverse : hz.toInteger ^ 28 * hz.toInteger = 1 := by rw [←pow_succ]; exact power
  refine VariableConductorIdeals.no_inverted τ gen J τ_comm (VariableConductorGenerator.j_sq E h)
    power inverse ?_ (by decide : Odd 7) period hξ (j_xi E h hξ.pow_eq_one) norms classes
  intro ρ eq
  exact sep ρ (congrArg (fun a : 𝓞 E => (a:E)) eq)

open scoped Classical
abbrev Character := {χ : DirichletCharacter ℂ 203 // χ 190 = 1}
scoped instance : Fintype Character := Fintype.ofFinite _
def evenChars : Finset Character := Finset.univ.filter (fun χ => χ.1 ≠ 1 ∧ χ.1.Even)

#print axioms degree
#print axioms no_inverted
end
end Proofs.Beal.Variable203Field
