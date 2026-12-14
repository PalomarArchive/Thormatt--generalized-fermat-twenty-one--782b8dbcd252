module

public import Proofs.Beal.VariableSum
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Tactic

/-! # Real factors via the relative norm

Remove the single conductor factor in the full cyclotomic ring. The
normalized linear factor and its complementary factor are coprime, so
its principal ideal is a q-th power. Take the ideal norm to the real
field before testing principality. This needs only the image of the
q-torsion under the relative norm.
-/

@[expose] public section
namespace Proofs.Beal.VariableRealFactor
open NumberField VariableQuotient
noncomputable section
set_option maxHeartbeats 800000

abbrev F (K : Type*) [Field K] := ↥(maximalRealSubfield K)
abbrev O (K : Type*) [Field K] := 𝓞 (F K)

variable {K : Type*} [Field K] [NumberField K] {p q : ℕ}

/-- Only the norms of ideals whose q-th powers are principal are tested. -/
def NormClasses (q : ℕ) (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ I : Ideal (𝓞 K), (I^q).IsPrincipal → (Ideal.relNorm (O K) I).IsPrincipal

private theorem norm_principal {I : Ideal (𝓞 K)} (h : I.IsPrincipal) :
    (Ideal.relNorm (O K) I).IsPrincipal := by
  obtain ⟨x,hx⟩ := h
  rw [hx, Ideal.relNorm_singleton]
  exact ⟨_,rfl⟩

theorem NormClasses.of_real (hc : q.Coprime (classNumber (F K))) : NormClasses q K := by
  intro I hI
  apply Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime hc
  rw [← map_pow]
  exact norm_principal hI

theorem NormClasses.of_full (hc : q.Coprime (classNumber K)) : NormClasses q K :=
  fun _ hI => norm_principal (Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime hc hI)

section Linear

variable [hp : Fact p.Prime] {z : K} (hz : IsPrimitiveRoot z p)
include hz

omit [NumberField K] in
private theorem normalize (hpo : Odd p) {a b : ℤ} {e : ℕ} (hab : IsCoprime a b)
    (cases : e = 0 ∨ e = 1) (ram : e = 1 ↔ (p : ℤ) ∣ a+b) :
    ∃ G : 𝓞 K, (a : 𝓞 K) + b*hz.toInteger = (hz.toInteger-1)^e * G ∧
      IsCoprime G (hz.toInteger-1) := by
  let π := hz.toInteger - 1
  have hlt : 2 < p := lt_of_le_of_ne hp.out.two_le (by
    intro he
    exact Nat.not_even_iff_odd.mpr hpo (he ▸ even_two))
  have hπ : π^2 ∣ (p : 𝓞 K) :=
    (pow_dvd_pow π (show 2 ≤ p-1 by omega)).trans
      (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hz).dvd
  have hd : π ∣ (p : 𝓞 K) := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hπ
  rcases cases with rfl | rfl
  · have hs : IsCoprime (a+b) (p : ℤ) :=
      ((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr
        (fun h => Nat.zero_ne_one (ram.mpr h))).symm
    have cop : IsCoprime ((a : 𝓞 K)+b) π :=
      IsCoprime.of_isCoprime_of_dvd_right (by simpa using hs.intCast (R := 𝓞 K)) hd
    exact ⟨(a : 𝓞 K)+b + π*b, by dsimp [π]; ring, cop.add_mul_left_left _⟩
  · have hs : (p : 𝓞 K) ∣ (a : 𝓞 K)+b := by
      simpa using map_dvd (Int.castRingHom (𝓞 K)) (ram.mp rfl)
    have cop : IsCoprime (b : 𝓞 K) π := by
      have hb : IsCoprime ((a : 𝓞 K)+b) (b : 𝓞 K) := by
        simpa using (hab.intCast (R := 𝓞 K)).add_mul_left_left 1
      exact hb.symm.of_isCoprime_of_dvd_right (hd.trans hs)
    obtain ⟨w,hw⟩ := hπ.trans hs
    refine ⟨(b : 𝓞 K)+π*w, ?_, cop.add_mul_left_left _⟩
    dsimp [π] at hw ⊢
    linear_combination hw

/-- The normalized linear factor generates a q-th power ideal upstairs. -/
theorem power_ideal (hpo : Odd p) {a b c : ℤ} {e : ℕ} (hab : IsCoprime a b)
    (he : a^p+b^p = c^q) (cases : e = 0 ∨ e = 1) (ram : e = 1 ↔ (p : ℤ) ∣ a+b) :
    ∃ (G : 𝓞 K) (I : Ideal (𝓞 K)),
      (a : 𝓞 K) + b*hz.toInteger = (hz.toInteger-1)^e * G ∧
      I^q = Ideal.span {G} := by
  obtain ⟨G,hG,hπ⟩ := normalize hz hpo hab cases ram
  let t := hz.toInteger
  let π := t-1
  let B : 𝓞 K := b*t
  let E := ∑ i ∈ Finset.range p, (a : 𝓞 K)^i * (-B)^(p-1-i)
  have hz' : t^p = 1 := hz.toInteger_isPrimitiveRoot.pow_eq_one
  have hE : ((a : 𝓞 K)+B)*E = (c : 𝓞 K)^q := by
    have h : (a : 𝓞 K)^p + (b : 𝓞 K)^p = (c : 𝓞 K)^q := by exact_mod_cast he
    rw [← h, mul_comm]
    simpa [E,B,hpo.neg_pow,mul_pow,hz'] using geom_sum₂_mul (a : 𝓞 K) (-B) p
  have hprod : G * (π^e*E) = (c : 𝓞 K)^q := by
    rw [mul_left_comm, ← mul_assoc]
    exact (congrArg (· * E) hG.symm).trans hE
  have cop : IsCoprime G (π^e*E) := by
    have gp : IsCoprime G (p : 𝓞 K) :=
      hπ.pow_right.of_isCoprime_of_dvd_right
        (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hz).symm.dvd
    have gt : IsCoprime t (a : 𝓞 K) :=
      isCoprime_one_left.of_isCoprime_of_dvd_left
        (hz.toInteger_isPrimitiveRoot.isUnit hp.out.ne_zero).dvd
    have gd : G ∣ (a : 𝓞 K)+B := hG ▸ dvd_mul_left _ _
    have ga : IsCoprime G (a : 𝓞 K) := by
      apply IsCoprime.of_isCoprime_of_dvd_left _ gd
      simpa [B,add_comm] using
        ((hab.symm.intCast (R := 𝓞 K)).mul_left gt).add_mul_left_left 1
    have hr : G ∣ E - p * (a : 𝓞 K)^(p-1) := by
      have hd : G ∣ (a : 𝓞 K) - -B := by simpa using gd
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at hd ⊢
      simp only [E, RingHom.map_geom_sum₂, ← hd, geom_sum₂_self, map_mul, map_pow, map_natCast]
    obtain ⟨r,hr⟩ := hr
    rw [sub_eq_iff_eq_add'.mp hr]
    exact hπ.pow_right.mul_right ((gp.mul_right ga.pow_right).add_mul_left_right r)
  have gcd := Ideal.isCoprime_iff_gcd.mp ((Ideal.isCoprime_span_singleton_iff _ _).mpr cop)
  have eq : Ideal.span {G} * Ideal.span {π^e*E} = (Ideal.span {(c : 𝓞 K)})^q := by
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow, hprod]
  obtain ⟨I,hI⟩ := exists_associated_pow_of_mul_eq_pow (gcd ▸ isUnit_one) eq
  exact ⟨G,I,hG,associated_iff_eq.mp hI⟩

end Linear

variable [IsCMField K]

/-- Integral norm in a CM field as the product of the two conjugates. -/
theorem map_norm (x : 𝓞 K) :
    algebraMap (O K) K (Algebra.intNorm (O K) (𝓞 K) x) =
      (x : K) * IsCMField.complexConj K x := by
  classical
  let G := Gal(K/F K)
  have ne : (1 : G) ≠ IsCMField.complexConj K := (IsCMField.complexConj_ne_one K).symm
  have pair : ({1,IsCMField.complexConj K} : Finset G) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_pair ne, Finset.card_univ, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]
  rw [IsScalarTower.algebraMap_apply (O K) (F K) K, Algebra.algebraMap_intNorm (L := K),
    Algebra.norm_eq_prod_automorphisms, ← pair, Finset.prod_pair ne]
  rfl

variable [hp : Fact p.Prime] {z : K} (hz : IsPrimitiveRoot z p)

/-- The real conductor parameter (ζ−1)(ζ⁻¹−1). -/
def delta : O K := Algebra.intNorm (O K) (𝓞 K) (hz.toInteger-1)

/-- The real quadratic factor. -/
def quadratic (a b : ℤ) : O K :=
  ((a : O K)+b)^2 - delta hz * ((a : O K)*b)

include hz

private theorem conj_root : IsCMField.complexConj K z = z⁻¹ := by
  let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  apply φ.injective
  rw [map_inv₀, IsCMField.complexEmbedding_complexConj]
  apply (Complex.inv_eq_conj _).symm
  exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,hz.pow_eq_one,map_one])
    hp.out.ne_zero

theorem map_delta : algebraMap (O K) K (delta hz) = 2 - (z+z⁻¹) := by
  have h := hz.ne_zero hp.out.ne_zero
  rw [delta, map_norm]
  change (z-1)*(IsCMField.complexConj K (z-1)) = _
  rw [map_sub, map_one, conj_root hz]
  field_simp
  ring

theorem quadratic_norm (a b : ℤ) : quadratic hz a b =
    Algebra.intNorm (O K) (𝓞 K) ((a : 𝓞 K)+b*hz.toInteger) := by
  apply FaithfulSMul.algebraMap_injective (O K) K
  rw [map_norm, quadratic, map_sub, map_pow, map_add, map_mul, map_delta,
    map_mul, map_intCast, map_intCast]
  change _ = ((a : K)+b*z)*IsCMField.complexConj K ((a : K)+b*z)
  rw [map_add,map_mul,map_intCast,map_intCast,conj_root hz]
  have h := hz.ne_zero hp.out.ne_zero
  field_simp
  ring

/-- Squared conductor scale without choosing a square root of the unit. -/
theorem ramification_scale : Associated (delta hz ^ (p-1)) ((p : O K)^2) := by
  have h := (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hz).map
    (Algebra.intNorm (O K) (𝓞 K))
  have hnorm : Algebra.intNorm (O K) (𝓞 K) (p : 𝓞 K) = (p : O K)^2 := by
    apply FaithfulSMul.algebraMap_injective (O K) K
    rw [map_norm, map_pow, map_natCast]
    change (p : K)*IsCMField.complexConj K (p : K) = (p : K)^2
    rw [map_natCast,sq]
  rwa [delta, ← map_pow, ← hnorm]

theorem delta_dvd : delta hz ∣ (p : O K)^2 :=
  (dvd_pow_self _ (Nat.sub_pos_of_lt hp.out.one_lt).ne').trans (ramification_scale hz).dvd

theorem delta_ne_zero : delta hz ≠ 0 :=
  ne_zero_of_dvd_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.out.ne_zero)) (delta_dvd hz)

theorem quadratic_ne_zero (hpo : Odd p) {a b c : ℤ} (he : a^p+b^p = c^q) (hc : c ≠ 0) :
    quadratic hz a b ≠ 0 := by
  intro h
  rw [quadratic_norm, Algebra.intNorm_eq_zero] at h
  exact linear_ne hpo hz he hc (congrArg (algebraMap (𝓞 K) K) h)

/-- Principalize the norm of the ideal root to obtain the real unit factor. -/
theorem unit_representation (hpo : Odd p) (classes : NormClasses q K) {a b c : ℤ}
    {e : ℕ} (hab : IsCoprime a b) (he : a^p+b^p = c^q)
    (cases : e = 0 ∨ e = 1) (ram : e = 1 ↔ (p : ℤ) ∣ a+b) :
    ∃ (ε : (O K)ˣ) (w : O K), quadratic hz a b = (delta hz)^e * ((ε : O K)*w^q) := by
  obtain ⟨G,I,hG,hI⟩ := power_ideal hz hpo hab he cases ram
  obtain ⟨w,hw⟩ := classes I (hI ▸ ⟨G,rfl⟩)
  have h := congrArg (Ideal.relNorm (O K)) hI
  rw [map_pow, hw, Ideal.span_singleton_pow, Ideal.relNorm_singleton] at h
  obtain ⟨ε,hε⟩ := Ideal.span_singleton_eq_span_singleton.mp h
  refine ⟨ε,w,?_⟩
  rw [quadratic_norm,hG,map_mul,map_pow,← hε,mul_comm (w^q),delta]

#print axioms NormClasses.of_real
#print axioms NormClasses.of_full
#print axioms power_ideal
#print axioms map_norm
#print axioms map_delta
#print axioms quadratic_norm
#print axioms ramification_scale
#print axioms delta_dvd
#print axioms delta_ne_zero
#print axioms quadratic_ne_zero
#print axioms unit_representation

end
end Proofs.Beal.VariableRealFactor
