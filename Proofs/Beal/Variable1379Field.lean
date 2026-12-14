module

public import Proofs.Beal.VariableConductorGenerator
public import Proofs.Beal.VariableConductorIdeals
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.Tactic

/-! # The tame cyclotomic field at 1379

The class 1198 is 16 modulo 197 and 1 modulo 7. Its order is forty-nine.
Its fixed field has degree 24, and the corresponding characters are
exactly those taking value 1 at 1198.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Field

open NumberField VariableAwayFields IsCyclotomicExtension.Rat
noncomputable section
set_option maxHeartbeats 11176000
set_option maxRecDepth 8000

scoped instance : Fact (Nat.Prime 197) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev E := CyclotomicField 1379 ℚ
scoped instance : IsCyclotomicExtension {1379} ℚ E := CyclotomicField.isCyclotomicExtension 1379 ℚ
scoped instance : IsCyclotomicExtension {197*7} ℚ E := CyclotomicField.isCyclotomicExtension 1379 ℚ
scoped instance : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {1379} ℚ E

theorem h : Range 197 7 := ⟨by decide, by decide⟩
abbrev J := VariableAwayFields.j E h

abbrev ζ := IsCyclotomicExtension.zeta 1379 ℚ E
theorem prim : IsPrimitiveRoot ζ 1379 := IsCyclotomicExtension.zeta_spec 1379 ℚ E

def step : (ZMod 1379)ˣ := ⟨1198, 1219, by decide, by decide⟩
def σ : Gal(E/ℚ) := (galEquivZMod 1379 E).symm step

theorem σ_pow {x : E} (hx : x ^ 1379 = 1) : σ x = x ^ 1198 := by
  rw [galEquivZMod_apply_of_pow_eq 1379 E σ hx, σ, MulEquiv.apply_symm_apply]
  rfl

theorem σ_order : orderOf σ = 49 := by
  rw [← MulEquiv.orderOf_eq (galEquivZMod 1379 E) σ,σ,MulEquiv.apply_symm_apply]
  exact orderOf_eq_prime_pow (p := 7) (n := 1)
    (fun eq => (by decide : step.val ^ (7^1) ≠ 1)
      (by rw [← Units.val_pow_eq_pow_val, eq, Units.val_one]))
    (by apply Units.ext; rw [Units.val_pow_eq_pow_val,Units.val_one]; decide)

abbrev base := IntermediateField.fixedField (Subgroup.zpowers σ)
abbrev K := ↥base

theorem mem_base (x : E) : x ∈ base ↔ σ x = x := by
  rw [base, IntermediateField.mem_fixedField_iff, Subgroup.forall_mem_zpowers]
  exact MulAction.mem_fixedBy_zpowers_iff_mem_fixedBy (g:=σ)

theorem degq : Module.finrank K E = 49 :=
  (IntermediateField.finrank_fixedField_eq_card (Subgroup.zpowers σ)).trans
    ((Nat.card_zpowers _).trans σ_order)

theorem degree : Module.finrank ℚ K = 24 := by
  have d := Module.finrank_mul_finrank ℚ K E
  rw [degq, IsCyclotomicExtension.Rat.finrank 1379 E, show Nat.totient 1379 = 1176 by decide] at d
  omega

def τ : E ≃ₐ[K] E :=
  IntermediateField.subgroupEquivAlgEquiv (Subgroup.zpowers σ) ⟨σ,Subgroup.mem_zpowers _⟩

theorem τ_pow {x : E} (hx : x ^ 1379 = 1) : τ x = x ^ 1198 := σ_pow hx

theorem gen (ρ : Gal(E/K)) : ρ ∈ Subgroup.zpowers τ := by
  let H := Subgroup.zpowers σ
  let φ := IntermediateField.subgroupEquivAlgEquiv H
  let t : H := ⟨σ,Subgroup.mem_zpowers _⟩
  obtain ⟨u,rfl⟩ := φ.surjective ρ
  obtain ⟨n,hn⟩ := u.property
  have eq : t^n = u := Subtype.ext hn
  exact ⟨n,(map_zpow φ t n).symm.trans (congrArg φ eq)⟩

theorem period : τ^49 = 1 := by
  have card : Nat.card Gal(E/K) = 49 := by rw [IsGalois.card_aut_eq_finrank,degq]
  have eq : τ ^ Nat.card Gal(E/K) = 1 := pow_card_eq_one'
  rwa [card] at eq

theorem τ_comm : τ.toRingEquiv * J = J * τ.toRingEquiv := by
  have eq : σ * sigma E h = sigma E h * σ := by
    apply (galEquivZMod 1379 E).injective
    rw [map_mul,map_mul]
    exact mul_comm _ _
  exact congrArg AlgEquiv.toRingEquiv eq

theorem xi_mem : xi E h ∈ base := by
  apply (mem_base _).mpr
  have eq := (xi_primitive E h).pow_eq_one
  rw [σ_pow (by change xi E h ^ (7*197) = 1; rw [pow_mul, eq, one_pow]),
    pow_eq_pow_of_modEq (by decide : 1198 ≡ 1 [MOD 7]) eq, pow_one]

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
    rw [←orderOf_eq_one_iff,←Nat.dvd_one,←(show Nat.gcd 197 7 = 1 by decide)]
    apply Nat.dvd_gcd
    · apply orderOf_dvd_of_pow_eq_one
      rw [div_pow,←map_pow,show ρ (ζ^197) = ζ^197 from fx,div_self (pow_ne_zero _ ne)]
    · apply orderOf_dvd_of_pow_eq_one
      rw [div_pow,←map_pow,show ρ (ζ^7) = ζ^7 from fixed,div_self (pow_ne_zero _ ne)]
  have eq : (ρ.restrictScalars ℚ).toAlgHom = (1 : Gal(E/ℚ)).toAlgHom := by
    apply (prim.powerBasis ℚ).algHom_ext
    rw [prim.powerBasis_gen ℚ]
    exact (div_eq_one_iff_eq ne).mp he
  exact AlgEquiv.ext (fun x => DFunLike.congr_fun eq x)

open scoped Classical
abbrev Character := {χ : DirichletCharacter ℂ 1379 // χ 1198 = 1}
scoped instance : Fintype Character := Fintype.ofFinite _
def evenChars : Finset Character := Finset.univ.filter (fun χ => χ.1 ≠ 1 ∧ χ.1.Even)

#print axioms degree
#print axioms period
end
end Proofs.Beal.Variable1379Field
