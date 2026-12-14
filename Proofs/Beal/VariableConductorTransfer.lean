module

public import Proofs.Beal.VariableConductorIdeals
import all Proofs.Beal.VariableTransfer
public import Proofs.Beal.VariableConductorAmbiguous
public import Proofs.Beal.VariableExceptional
import Mathlib.Tactic

/-! # Descent through the inverted classes alone

After extension, the normalized ideal is the image of a class from K.
Its quotient by the conjugate is therefore killed by any exponent
annihilating inverted classes of K. No bound on fixed classes is needed.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorTransfer
open NumberField IsDedekindDomain VariableClassAction FractionalIdeal
open VariableQuotient (FI)
open VariableConductorNormalize (reduced)
open VariableConductorTrace (act extension)
open VariableConductorAmbiguous (UnitNorms)
open VariableDetection (NoInvertedClasses)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1800000
variable {p q : ℕ} {K E : Type*} [Field K] [Field E] [NumberField K] [NumberField E]

open VariableConductorIdeals (invariant away)
variable [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
variable (τ : Gal(E/K)) (gen : ∀ σ, σ ∈ Subgroup.zpowers τ)
variable (j : E ≃+* E) (j₀ : K ≃+* K)
    (compat : ∀ x, j (algebraMap K E x) = algebraMap K E (j₀ x))
    (square : j₀^2=1)
    {d : ℕ} (ann : ∀ x : ClassGroup (𝓞 K), action K j₀ x = x⁻¹ → x^d=1)

include compat square ann in
omit [FiniteDimensional K E] [IsGalois K E] in
theorem annihilated {J : (FI E)ˣ} {A : Ideal (𝓞 E)}
    (ha : (A:FI E) = (J:FI E)) (hd : extension K A = A) :
    ClassGroup.mk E (J / ideal E j J) ^ d = 1 := by
  let B := A.comap (algebraMap (𝓞 K) (𝓞 E))
  have nb : B ≠ ⊥ := by
    intro h
    change Ideal.map (algebraMap (𝓞 K) (𝓞 E)) B = A at hd
    rw [h,Ideal.map_bot] at hd
    exact J.ne_zero (by rw [←ha,←hd,coeIdeal_bot])
  let U := Units.mk0 (B:FI K) (coeIdeal_ne_zero.mpr nb)
  have same : ClassGroup.extendedHom (𝓞 K) (𝓞 E) (ClassGroup.mk K U) = ClassGroup.mk E J := by
    rw [VariableTransfer.extend_mk]
    apply congrArg (ClassGroup.mk E)
    apply Units.ext
    change extendedHom E (𝓞 E) (B:FI K) = (J:FI E)
    rw [extendedHom_coeIdeal_eq_map,←ha]
    exact congrArg (fun i : Ideal (𝓞 E) => (i:FI E)) hd
  have comp (x : 𝓞 K) : RingOfIntegers.mapRingEquiv j (algebraMap (𝓞 K) (𝓞 E) x) =
      algebraMap (𝓞 K) (𝓞 E) (RingOfIntegers.mapRingEquiv j₀ x) :=
    RingOfIntegers.ext (compat x)
  have conj : ClassGroup.extendedHom (𝓞 K) (𝓞 E) (ClassGroup.mk K (ideal K j₀ U)) =
      ClassGroup.mk E (ideal E j J) := by
    rw [←action_mk E,←same,VariableTransfer.extend_mk,VariableTransfer.extend_mk,action_mk]
    apply congrArg (ClassGroup.mk E)
    apply Units.ext
    exact (VariableTransfer.equivariant comp (U:FI K)).symm
  have inv : action K j₀ (ClassGroup.mk K (U / ideal K j₀ U)) =
      (ClassGroup.mk K (U / ideal K j₀ U))⁻¹ := by
    rw [action_mk,map_div (ideal K j₀),←ideal_mul,←pow_two,square,ideal_one,
      ←map_inv,inv_div]
  rw [map_div,←same,←conj,←map_div,←map_div,←map_pow,ann _ inv,map_one]

variable (comm : τ.toRingEquiv*j=j*τ.toRingEquiv)
  (hj : j^2=1)
variable (hp : 0 < p) {z t : 𝓞 E} (hz : z^p=1) (ht : t*z=1)
    (sep : ∀ σ : Gal(E/K), act σ z = z → σ=1)
    (fixed : ∀ v : HeightOneSpectrum (𝓞 E), (p:𝓞 E) ∈ v.asIdeal →
      v.asIdeal.map (RingOfIntegers.mapRingEquiv j) = v.asIdeal)

include compat square ann gen comm hj hp hz ht sep fixed in
theorem stable (ho : Odd q) (classes : q.Coprime d)
    (I : (FI E)ˣ) (hi : ideal E τ.toRingEquiv I = I)
    (kill : ClassGroup.mk E I ^ q = 1)
    (inv : action E j (ClassGroup.mk E I) = (ClassGroup.mk E I)⁻¹) : ClassGroup.mk E I = 1 := by
  obtain ⟨A,ha,hcop⟩ := VariableConductorNormalize.integral I j hj
  have hs := invariant τ gen ha (VariableConductorNormalize.fixed I j τ.toRingEquiv comm hi)
  have hd := VariableConductorTrace.descended K A hs hz ht sep (away j fixed hp hcop)
  have h3 := annihilated j j₀ compat square ann ha hd
  rw [VariableConductorNormalize.quotient I j hj,map_div,←action_mk,inv,
    div_inv_eq_mul,←pow_two,←pow_mul] at h3
  have cop : q.Coprime (2*d) := (Nat.coprime_two_right.mpr ho).mul_right classes
  rw [←orderOf_eq_one_iff,←Nat.dvd_one,←cop]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one kill) (orderOf_dvd_of_pow_eq_one h3)

include compat square ann gen comm hj hz ht sep in
theorem no_inverted [hpP : Fact p.Prime] [hq : Fact q.Prime]
    [IsCyclotomicExtension {p*q} ℚ E] (ho : Odd q) (period : τ^q=1)
    {ξ : E} (hξ : IsPrimitiveRoot ξ q) (fix : j ξ = ξ)
    (norms : UnitNorms K E j) (classes : q.Coprime d) :
    NoInvertedClasses q j :=
  VariableConductorAmbiguous.no_inverted τ gen j ho period comm hj norms
    (stable τ gen j j₀ compat square ann comm hj hpP.out.pos hz ht sep (VariableExceptional.exceptional_ideal j hξ fix)
      ho classes)

#print axioms no_inverted
#print axioms annihilated
#print axioms stable
end
end Proofs.Beal.VariableConductorTransfer
