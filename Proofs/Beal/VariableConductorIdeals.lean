module

public import Proofs.Beal.VariableConductorNormalize
public import Proofs.Beal.VariableConductorAmbiguous
public import Proofs.Beal.VariableExceptional
import Mathlib.Tactic

/-! # Inverted classes in the cyclic extension

The class of the normalized ideal is killed by the class number of the
smaller field. The quotient by its conjugate therefore has the same
bound and equals the square of the original class. Odd q suffices.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorIdeals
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

theorem away (j : E ≃+* E)
    (fixed : ∀ v : HeightOneSpectrum (𝓞 E), (p:𝓞 E) ∈ v.asIdeal →
      v.asIdeal.map (RingOfIntegers.mapRingEquiv j) = v.asIdeal)
    (hp : 0 < p) {A : Ideal (𝓞 E)}
    (h : A ⊔ A.map (RingOfIntegers.mapRingEquiv j).toRingHom = ⊤) :
    ∃ u ∈ A, (p:𝓞 E) ∣ 1-u := by
  have cop : IsCoprime A (Ideal.span {(p:𝓞 E)}) := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra bad
    obtain ⟨P,hP,hsub⟩ := Ideal.exists_le_maximal _ bad
    have hA := le_sup_left.trans hsub
    have hp' : (p:𝓞 E) ∈ P := by
      have hs : Ideal.span {(p:𝓞 E)} ≤ P := le_sup_right.trans hsub
      exact hs (Ideal.subset_span (Set.mem_singleton _))
    have nz : P ≠ ⊥ := by
      intro d
      rw [d,Ideal.mem_bot] at hp'
      exact Nat.cast_ne_zero.mpr hp.ne' hp'
    let v : HeightOneSpectrum (𝓞 E) := ⟨P,hP.isPrime,nz⟩
    have e : P.map (RingOfIntegers.mapRingEquiv j).toRingHom = P := fixed v hp'
    have hm : A.map (RingOfIntegers.mapRingEquiv j).toRingHom ≤ P :=
      (Ideal.map_mono hA).trans_eq e
    exact hP.ne_top (top_le_iff.mp (h ▸ sup_le hA hm))
  obtain ⟨u,hu,y,hy,eq⟩ := Ideal.isCoprime_iff_exists.mp cop
  refine ⟨u,hu,?_⟩
  rw [←eq,add_sub_cancel_left]
  exact Ideal.mem_span_singleton.mp hy

variable [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
variable (τ : Gal(E/K)) (gen : ∀ σ, σ ∈ Subgroup.zpowers τ)

omit [NumberField K] [IsGalois K E] in
include gen in
theorem invariant {A : Ideal (𝓞 E)} {J : (FI E)ˣ}
    (ha : (A:FI E) = (J:FI E)) (hi : ideal E τ.toRingEquiv J = J)
    (σ : Gal(E/K)) (x : 𝓞 E) (hx : x ∈ A) : act σ x ∈ A := by
  have h : ideal E σ.toRingEquiv J = J := by
    obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (gen σ)
    change ideal E (τ^n).toRingEquiv J = J
    induction n with
    | zero => exact ideal_one E J
    | succ n ih =>
      rw [pow_succ']
      change ideal E (τ.toRingEquiv * (τ^n).toRingEquiv) J = J
      rw [ideal_mul,ih,hi]
  have hx' := Ideal.mem_map_of_mem (act σ).toRingHom hx
  exact (VariableConductorNormalize.stable_integral J ha σ.toRingEquiv h) ▸ hx'

variable (K) in
omit [FiniteDimensional K E] [IsGalois K E] in
theorem annihilated {J : (FI E)ˣ} {A : Ideal (𝓞 E)}
    (ha : (A:FI E) = (J:FI E)) (hd : extension K A = A) :
    (ClassGroup.mk E J)^classNumber K = 1 := by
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
  rw [←same,←map_pow,show ClassGroup.mk K U ^ classNumber K = 1 from pow_card_eq_one,map_one]

variable (j : E ≃+* E) (comm : τ.toRingEquiv*j=j*τ.toRingEquiv)
  (hj : j^2=1)
variable (hp : 0 < p) {z t : 𝓞 E} (hz : z^p=1) (ht : t*z=1)
    (sep : ∀ σ : Gal(E/K), act σ z = z → σ=1)
    (fixed : ∀ v : HeightOneSpectrum (𝓞 E), (p:𝓞 E) ∈ v.asIdeal →
      v.asIdeal.map (RingOfIntegers.mapRingEquiv j) = v.asIdeal)

include gen comm hj hp hz ht sep fixed in
theorem stable (ho : Odd q) (classes : q.Coprime (classNumber K))
    (I : (FI E)ˣ) (hi : ideal E τ.toRingEquiv I = I)
    (kill : ClassGroup.mk E I ^ q = 1)
    (inv : action E j (ClassGroup.mk E I) = (ClassGroup.mk E I)⁻¹) : ClassGroup.mk E I = 1 := by
  obtain ⟨A,ha,hcop⟩ := VariableConductorNormalize.integral I j hj
  have hs := invariant τ gen ha (VariableConductorNormalize.fixed I j τ.toRingEquiv comm hi)
  have hd := VariableConductorTrace.descended K A hs hz ht sep (away j fixed hp hcop)
  have h1 := annihilated K ha hd
  have h2 : ClassGroup.mk E (ideal E j (reduced I j)) ^ classNumber K = 1 := by
    rw [←action_mk,←map_pow,h1,map_one]
  have h3 := congrArg₂ (· / ·) h1 h2
  rw [←div_pow,←map_div,VariableConductorNormalize.quotient I j hj,map_div,←action_mk,inv,
    div_inv_eq_mul,←pow_two,←pow_mul,_root_.div_one] at h3
  have cop : q.Coprime (2*classNumber K) := (Nat.coprime_two_right.mpr ho).mul_right classes
  rw [←orderOf_eq_one_iff,←Nat.dvd_one,←cop]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one kill) (orderOf_dvd_of_pow_eq_one h3)

include gen comm hj hz ht sep in
theorem no_inverted [hpP : Fact p.Prime] [hq : Fact q.Prime]
    [IsCyclotomicExtension {p*q} ℚ E] (ho : Odd q) (period : τ^q=1)
    {ξ : E} (hξ : IsPrimitiveRoot ξ q) (fix : j ξ = ξ)
    (norms : UnitNorms K E j) (classes : q.Coprime (classNumber K)) :
    NoInvertedClasses q j :=
  VariableConductorAmbiguous.no_inverted τ gen j ho period comm hj norms
    (stable τ gen j comm hj hpP.out.pos hz ht sep (VariableExceptional.exceptional_ideal j hξ fix)
      ho classes)

#print axioms no_inverted
#print axioms away
#print axioms annihilated
#print axioms stable
end
end Proofs.Beal.VariableConductorIdeals
