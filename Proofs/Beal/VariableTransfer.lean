module

public import Proofs.Beal.VariableDetection
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.Tactic

/-! # Pulling class tests down a cyclotomic tower

Extension of ideals is injective on q-torsion if the relative degree is
coprime to q. Equivariance on fractional ideals allows the same descent
for the test on exactly inverted ideals.
-/

@[expose] public section
namespace Proofs.Beal.VariableTransfer
open NumberField FractionalIdeal
open VariableQuotient (FI)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 900000

variable {C E : Type*} [Field C] [Field E] [NumberField C] [NumberField E]
variable {p q : ℕ}

private theorem transport (σ : (𝓞 C) ≃+* (𝓞 C)) (I : Ideal (𝓞 C)) :
    ringEquivOfRingEquiv C C σ (I : FI C) = (I.map σ.toRingHom : FI C) := by
  let : RingHomInvPair (σ : (𝓞 C) →+* (𝓞 C)) σ.symm := RingHomInvPair.of_ringEquiv _
  let : RingHomInvPair (σ.symm : (𝓞 C) →+* (𝓞 C)) σ := RingHomInvPair.of_ringEquiv σ.symm
  let e := IsFractionRing.semilinearEquivOfRingEquiv C C σ
  apply FractionalIdeal.ext
  intro t
  change t ∈ Submodule.map e.toLinearMap (I : FI C).val ↔ _
  rw [Submodule.mem_map, FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 C)⁰).mp hy
    exact ⟨σ a, Ideal.mem_map_of_mem _ ha,
      (IsFractionRing.semilinearEquivOfRingEquiv_algebraMap C C σ a).symm⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ σ.surjective).mp hb
    exact ⟨algebraMap (𝓞 C) C a, FractionalIdeal.mem_coeIdeal_of_mem _ ha,
      IsFractionRing.semilinearEquivOfRingEquiv_algebraMap C C σ a⟩

variable [Algebra C E]

private theorem equivariant {σ : (𝓞 C) ≃+* (𝓞 C)} {τ : (𝓞 E) ≃+* (𝓞 E)}
    (compat : ∀ x, τ (algebraMap (𝓞 C) (𝓞 E) x) = algebraMap (𝓞 C) (𝓞 E) (σ x))
    (I : FI C) :
    ringEquivOfRingEquiv E E τ (extendedHom E (𝓞 E) I) =
      extendedHom E (𝓞 E) (ringEquivOfRingEquiv C C σ I) := by
  obtain ⟨a,J,_,hI⟩ := I.exists_eq_spanSingleton_mul
  rw [hI,map_mul,map_mul,map_mul,map_mul,extendedHom_coeIdeal_eq_map,
    transport,transport,extendedHom_coeIdeal_eq_map,Ideal.map_map,Ideal.map_map]
  have he : τ.toRingHom.comp (algebraMap (𝓞 C) (𝓞 E)) =
      (algebraMap (𝓞 C) (𝓞 E)).comp σ.toRingHom := RingHom.ext compat
  rw [he,extendedHom_spanSingleton,ringEquivOfRingEquiv_spanSingleton,
    ringEquivOfRingEquiv_spanSingleton,extendedHom_spanSingleton]
  simp only [map_inv₀, IsFractionRing.map, IsLocalization.map_eq,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap,compat]

/-- Compatibility of extension and class formation using the given fraction fields. -/
theorem extend_mk (I : (FI C)ˣ) :
    ClassGroup.extendedHom (𝓞 C) (𝓞 E) (ClassGroup.mk C I) =
      ClassGroup.mk E (Units.map (extendedHom E (𝓞 E)).toMonoidHom I) := by
  obtain ⟨J,hJ⟩ := ClassGroup.mk0_surjective (ClassGroup.mk C I)
  have he : ClassGroup.mk C (mk0 C J / I) = 1 := by
    rw [map_div, ClassGroup.mk_mk0, hJ, div_self']
  rw [ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff] at he
  obtain ⟨x,hx⟩ := he
  rw [← hJ,ClassGroup.extendedHom_mk0,← ClassGroup.mk_mk0 E]
  have hm : mk0 E (ClassGroup.extendedIdeal (𝓞 C) (𝓞 E) J) =
      Units.map (extendedHom E (𝓞 E)).toMonoidHom (mk0 C J) := by
    apply Units.ext
    rw [coe_mk0,Units.coe_map,coe_mk0]
    exact (extendedHom_coeIdeal_eq_map E (𝓞 E) J.val).symm
  rw [hm,← div_eq_one,← map_div,← map_div,ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff]
  rw [Units.coe_map,hx]
  exact ⟨_,extendedHom_spanSingleton E (𝓞 E) x⟩

/-- The kernel on ideal classes is killed by the extension degree. -/
theorem principal_power (x : ClassGroup (𝓞 C))
    (h : ClassGroup.extendedHom (𝓞 C) (𝓞 E) x = 1) : x ^ Module.finrank C E = 1 := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective x
  rw [ClassGroup.extendedHom_mk0, ClassGroup.mk0_eq_one_iff] at h
  obtain ⟨y,hy⟩ := h.principal
  change Ideal.map (algebraMap (𝓞 C) (𝓞 E)) I.val = Ideal.span {y} at hy
  have e := congrArg (Ideal.relNorm (𝓞 C)) hy
  rw [Ideal.relNorm_algebraMap,Ideal.relNorm_singleton] at e
  rw [IsFractionRing.finrank_eq (𝓞 C) C (𝓞 E) E,← map_pow]
  exact (ClassGroup.mk0_eq_one_iff _).mpr ⟨_,e⟩

theorem trivial_of_extension (cop : q.Coprime (Module.finrank C E))
    {x : ClassGroup (𝓞 C)} (hx : x^q = 1)
    (he : ClassGroup.extendedHom (𝓞 C) (𝓞 E) x = 1) : x = 1 := by
  rw [← orderOf_eq_one_iff,← Nat.dvd_one,← cop]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx)
    (orderOf_dvd_of_pow_eq_one (principal_power x he))

theorem classNumber_coprime [hq : Fact q.Prime] (cop : q.Coprime (Module.finrank C E))
    (hc : q.Coprime (classNumber E)) : q.Coprime (classNumber C) := by
  apply hq.out.coprime_iff_not_dvd.mpr
  intro hd
  have hcard : q ∣ Nat.card (ClassGroup (𝓞 C)) := by rw [Nat.card_eq_fintype_card]; exact hd
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' q hcard
  have he : x^q = 1 := hx ▸ pow_orderOf_eq_one x
  have h : ClassGroup.extendedHom (𝓞 C) (𝓞 E) x = 1 := by
    rw [← orderOf_eq_one_iff,← Nat.dvd_one,← hc]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (by rw [← map_pow,he,map_one])) orderOf_dvd_card
  rw [trivial_of_extension cop he h,orderOf_one] at hx
  exact hq.out.ne_one hx.symm

theorem inverted_classes (cop : q.Coprime (Module.finrank C E))
    {σ : C ≃+* C} {τ : E ≃+* E}
    (compat : ∀ x, τ (algebraMap C E x) = algebraMap C E (σ x))
    (test : VariableDetection.NoInvertedClasses q τ) :
    VariableDetection.NoInvertedClasses q σ := by
  intro I hx hi
  apply trivial_of_extension cop hx
  rw [extend_mk]
  apply test
  · rw [← extend_mk,← map_pow,hx,map_one]
  · have hc (x : 𝓞 C) : RingOfIntegers.mapRingEquiv τ (algebraMap (𝓞 C) (𝓞 E) x) =
        algebraMap (𝓞 C) (𝓞 E) (RingOfIntegers.mapRingEquiv σ x) := by
      apply RingOfIntegers.ext
      exact compat (x : C)
    change ringEquivOfRingEquiv E E _ (extendedHom E (𝓞 E) (I : FI C)) =
      (extendedHom E (𝓞 E) (I : FI C))⁻¹
    rw [equivariant hc,hi,map_inv₀]

section Cyclotomic
variable [hp : Fact p.Prime] [hq : Fact q.Prime]
  [IsCyclotomicExtension {p} ℚ C] [IsCyclotomicExtension {p*q} ℚ E]

/-- The relative degree in the prime-conductor tower. -/
theorem degree_eq (h : p ≠ q) : Module.finrank C E = q-1 := by
  have d := Module.finrank_mul_finrank ℚ C E
  rw [IsCyclotomicExtension.Rat.finrank p C, IsCyclotomicExtension.Rat.finrank (p*q) E,
    Nat.totient_mul ((Nat.coprime_primes hp.out hq.out).mpr h),
    Nat.totient_prime hq.out] at d
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hp.out.pos) d

theorem degree_coprime (h : p ≠ q) : q.Coprime (Module.finrank C E) := by
  rw [degree_eq h]
  exact hq.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hq.out.one_lt) (by have := hq.out.pos; omega))

theorem coprime_p (h : p ≠ q) (hc : q.Coprime (classNumber E)) : q.Coprime (classNumber C) :=
  classNumber_coprime (C:=C) (E:=E) (degree_coprime h) hc

theorem minus_p [IsCMField C] (h : p ≠ q) {j : E ≃+* E}
    (compat : ∀ x, j (algebraMap C E x) = algebraMap C E (IsCMField.complexConj C x))
    (test : VariableDetection.NoInvertedClasses q j) :
    VariableQuotient.NoInvertedClasses q C :=
  inverted_classes (σ := (IsCMField.complexConj C).toRingEquiv)
    (degree_coprime (C:=C) (E:=E) h) compat test

end Cyclotomic

#print axioms extend_mk
#print axioms principal_power
#print axioms classNumber_coprime
#print axioms inverted_classes
#print axioms degree_eq
#print axioms degree_coprime
#print axioms coprime_p
#print axioms minus_p

end
end Proofs.Beal.VariableTransfer
