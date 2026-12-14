module

public import Proofs.Beal.VariableConductorAmbiguous
public import Proofs.Beal.VariableConductorTrace
public import Proofs.Beal.VariableRealFactor
public import Proofs.Beal.VariableTransfer
import all Proofs.Beal.VariableTransfer
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.Tactic

/-! # Odd prime degree subfields of a prime cyclotomic field

Extend a stable ideal to the full field, remove the unique prime over p
and descend the remainder by traces. This gives the real norm class
hypothesis for p = 2q+1 with no numerical class group input.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorReal
open NumberField VariableClassAction VariableRealFactor FractionalIdeal Finset
open VariableQuotient (FI)
open VariableConductorTrace (act extension)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type*) [Field E] [NumberField E]

section Stable

/-- Clear a denominator by the product of all its conjugates. -/
theorem clear_stable (I : (FI E)ˣ)
    (fixed : ∀ σ : Gal(E/ℚ), ideal E σ.toRingEquiv I = I) :
    ∃ (a : E) (J : Ideal (𝓞 E)), (I:FI E) = spanSingleton (𝓞 E)⁰ a * (J:FI E) ∧
      ∀ σ : Gal(E/ℚ), J.map (act σ).toRingHom = J := by
  classical
  let A := (I:FI E)
  let b : 𝓞 E := A.den
  let d := ∏ σ : Gal(E/ℚ), act σ b
  have nb : b ≠ 0 := nonZeroDivisors.coe_ne_zero A.den
  have nd : d ≠ 0 := prod_ne_zero_iff.mpr fun σ _ he =>
    nb ((act σ).injective (he.trans (map_zero _).symm))
  have ne : (d:E) ≠ 0 := fun he => nd (RingOfIntegers.ext he)
  have stable (σ : Gal(E/ℚ)) : act σ d = d := by
    dsimp only [d]
    rw [map_prod]
    exact Equiv.prod_comp (Equiv.mulLeft σ) (fun τ : Gal(E/ℚ) => act τ b)
  have dvd : b ∣ d := dvd_prod_of_mem (fun σ : Gal(E/ℚ) => act σ b) (mem_univ 1)
  obtain ⟨u,hu⟩ := dvd
  let J := Ideal.span ({u} : Set (𝓞 E)) * A.num
  have eq : (J:FI E) = spanSingleton (𝓞 E)⁰ (algebraMap (𝓞 E) E d) * A := by
    rw [hu,map_mul,map_mul,mul_comm (spanSingleton _ (algebraMap (𝓞 E) E b)),mul_assoc]
    dsimp only [J,b]
    rw [den_mul_self_eq_num',coeIdeal_mul,coeIdeal_span_singleton]
  refine ⟨(algebraMap (𝓞 E) E d)⁻¹,J,?_,?_⟩
  · rw [eq,←mul_assoc,←map_mul,inv_mul_cancel₀ ne,map_one,one_mul]
  intro σ
  apply (FractionalIdeal.coeIdeal_inj (K:=E)).mp
  rw [←VariableTransfer.transport,eq,map_mul,ringEquivOfRingEquiv_spanSingleton,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap,stable]
  exact congrArg (spanSingleton (𝓞 E)⁰ (d:E) * ·) (congrArg Units.val (fixed σ))

end Stable

variable [IsCyclotomicExtension {p} ℚ E] {z : E} (hz : IsPrimitiveRoot z p)
include hz

private theorem separates (σ : Gal(E/ℚ)) (fix : act σ hz.toInteger = hz.toInteger) : σ = 1 := by
  have eq : σ.toAlgHom = (1 : Gal(E/ℚ)).toAlgHom := by
    apply (hz.powerBasis ℚ).algHom_ext
    rw [hz.powerBasis_gen ℚ]
    exact congrArg (fun a : 𝓞 E => (a:E)) fix
  exact AlgEquiv.ext (fun x => DFunLike.congr_fun eq x)

omit [IsCyclotomicExtension {p} ℚ E] in
private theorem ramified_fixed (σ : Gal(E/ℚ)) :
    (Ideal.span ({hz.toInteger-1} : Set (𝓞 E))).map (act σ).toRingHom =
      Ideal.span {hz.toInteger-1} := by
  have hs := hz.map_of_injective σ.injective
  rw [Ideal.map_span,Set.image_singleton,map_sub,map_one]
  exact Ideal.span_singleton_eq_span_singleton.mpr
    (IsCyclotomicExtension.Rat.associated_sub_one_of_isPrimitiveRoot p hz hs).symm

/-- Every integral ideal fixed by the full cyclotomic Galois group
is principal. The only possible exception in trace descent is generated
by the difference of the primitive root and one. -/
theorem stable_integral (I : Ideal (𝓞 E)) (ne : I ≠ 0)
    (fixed : ∀ σ : Gal(E/ℚ), I.map (act σ).toRingHom = I) : I.IsPrincipal := by
  let _ := IsCyclotomicExtension.isAbelianGalois {p} ℚ E
  let P := Ideal.span ({hz.toInteger-1} : Set (𝓞 E))
  have prime : Prime P := Ideal.prime_span_singleton_iff.mpr hz.zeta_sub_one_prime'
  obtain ⟨J,eq,nd⟩ := (prime.finiteMultiplicity_iff_ne_zero.mpr ne).exists_eq_pow_mul_and_not_dvd
  have stab (σ : Gal(E/ℚ)) : J.map (act σ).toRingHom = J := by
    apply mul_left_cancel₀ (pow_ne_zero (multiplicity P I) prime.ne_zero)
    have h := fixed σ
    have hp' : P.map (act σ).toRingHom = P := ramified_fixed E hz σ
    conv_lhs at h => arg 2; rw [eq]
    rw [Ideal.map_mul,Ideal.map_pow,hp'] at h
    exact h.trans eq
  have stab' (σ : Gal(E/ℚ)) (x : 𝓞 E) (hx : x ∈ J) : act σ x ∈ J :=
    (stab σ) ▸ (Ideal.mem_map_of_mem (act σ).toRingHom hx)
  have cop : ∃ u ∈ J, (p:𝓞 E) ∣ 1-u := by
    obtain ⟨x,hx,nx⟩ : ∃ x ∈ J, ¬hz.toInteger-1 ∣ x := by
      by_contra! all
      exact nd (Ideal.dvd_iff_le.mpr fun x hx => Ideal.mem_span_singleton.mpr (all x hx))
    obtain ⟨a,b,hab⟩ := IsCyclotomicExtension.Rat.isCoprime_of_not_zeta_sub_one_dvd p hz nx
    exact ⟨b*x,J.mul_mem_left _ hx,a,by rw [←hab,add_sub_cancel_right,mul_comm]⟩
  have root : hz.toInteger^p = 1 := RingOfIntegers.ext hz.pow_eq_one
  have inv : hz.toInteger^(p-1) * hz.toInteger = 1 := by
    rw [←pow_succ,Nat.sub_add_cancel hp.out.one_le,root]
  have desc := VariableConductorTrace.descended ℚ J stab' root inv (separates E hz) cop
  let _ : IsPrincipalIdealRing (𝓞 ℚ) := NumberField.classNumber_eq_one_iff.mp Rat.classNumber_eq
  obtain ⟨y,hy⟩ := (IsPrincipalIdealRing.principal (J.comap (algebraMap (𝓞 ℚ) (𝓞 E)))).principal
  have pr : J = Ideal.span {algebraMap (𝓞 ℚ) (𝓞 E) y} := by
    rw [←desc]
    unfold extension
    rw [hy,Ideal.map_span,Set.image_singleton]
  refine ⟨(hz.toInteger-1)^(multiplicity P I) * algebraMap (𝓞 ℚ) (𝓞 E) y,?_⟩
  change I = Ideal.span {(hz.toInteger-1)^(multiplicity P I) * algebraMap (𝓞 ℚ) (𝓞 E) y}
  rw [←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_pow,←pr]
  exact eq

/-- Any fractional ideal invariant under the full Galois group of
a prime cyclotomic field has trivial class. -/
theorem stable_fractional (I : (FI E)ˣ)
    (fixed : ∀ σ : Gal(E/ℚ), ideal E σ.toRingEquiv I = I) : ClassGroup.mk E I = 1 := by
  let _ := IsCyclotomicExtension.isAbelianGalois {p} ℚ E
  obtain ⟨a,J,eq,hJ⟩ := clear_stable E I fixed
  have ne : J ≠ 0 := by
    intro he
    exact I.ne_zero (by rw [eq,he]; simp)
  obtain ⟨b,hb⟩ := (stable_integral E hz J ne hJ).principal
  change J = Ideal.span {b} at hb
  rw [ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff]
  exact ⟨a * algebraMap (𝓞 E) E b,by rw [eq,hb,coeIdeal_span_singleton,map_mul]⟩

omit hz in
include hp in
/-- Odd prime degree subfields, with relative index prime to q. -/
theorem class_number_subfield (C : Type*) [Field C] [NumberField C] [Algebra C E]
    (ho : Odd q) (deg : Module.finrank ℚ C = q) (cop : q.Coprime (Module.finrank C E)) :
    q.Coprime (classNumber C) := by
  let _ := IsCyclotomicExtension.isAbelianGalois {p} ℚ E
  let _ := IsAbelianGalois.tower_bot ℚ C E
  have card : Nat.card Gal(C/ℚ) = q := by
    rw [IsGalois.card_aut_eq_finrank,deg]
  let _ := isCyclic_of_prime_card card
  obtain ⟨τ,gen⟩ := IsCyclic.exists_generator (α:=Gal(C/ℚ))
  have per : τ^q=1 := by rw [←card,pow_card_eq_one']
  apply VariableConductorAmbiguous.class_number_coprime_rat τ gen per (deg.symm ▸ ho)
  intro I fixed killed
  apply VariableTransfer.trivial_of_extension cop killed
  rw [VariableTransfer.extend_mk]
  apply stable_fractional E (IsCyclotomicExtension.zeta_spec p ℚ E)
  intro σ
  let δ := σ.restrictNormal C
  have all (n : ℕ) : ideal C (τ^n).toRingEquiv I = I := by
    induction n with
    | zero => exact ideal_one C I
    | succ n ih =>
      rw [pow_succ']
      change ideal C (τ.toRingEquiv * (τ^n).toRingEquiv) I = I
      rw [ideal_mul,ih,fixed]
  have fix : ideal C δ.toRingEquiv I = I := by
    obtain ⟨n,eq⟩ := mem_powers_iff_mem_zpowers.mpr (gen δ)
    rw [←eq]
    exact all n
  have compat (a : 𝓞 C) : act σ (algebraMap (𝓞 C) (𝓞 E) a) =
      algebraMap (𝓞 C) (𝓞 E) (act δ a) :=
    RingOfIntegers.ext (σ.restrictNormal_commutes C (a:C)).symm
  apply Units.ext
  exact (VariableTransfer.equivariant compat (I:FI C)).trans
    (congrArg (extendedHom E (𝓞 E)) (congrArg Units.val fix))

omit hz in
theorem class_number [IsCMField E] (hpq : p=2*q+1) (ho : Odd q) :
    q.Coprime (classNumber (F E)) := by
  have deg : Module.finrank ℚ (F E) = q := by
    have h := Module.finrank_mul_finrank ℚ (F E) E
    rw [IsCyclotomicExtension.Rat.finrank p E,Nat.totient_prime hp.out,
      Algebra.IsQuadraticExtension.finrank_eq_two (F E) E] at h
    omega
  exact class_number_subfield (p:=p) E (F E) ho deg
    (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; exact ho.coprime_two_right)

omit hz in
theorem norm_classes [IsCMField E] (hpq : p=2*q+1) (ho : Odd q) :
    NormClasses q E :=
  NormClasses.of_real (class_number E hpq ho)

#print axioms clear_stable
#print axioms stable_integral
#print axioms stable_fractional
#print axioms class_number_subfield
#print axioms class_number
#print axioms norm_classes

end
end Proofs.Beal.VariableConductorReal
