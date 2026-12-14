module

public import Proofs.Beal.VariableRealUnit
public import Proofs.Beal.VariableThreeQuotient
import all Proofs.Beal.VariableRealFactor
import all Proofs.Beal.VariableRealUnit
import Mathlib.Tactic

/-! # Real factors with coefficient three

The linear factor is prime to three. Thus the complementary factor in
its product with the normalized linear factor contains the coefficient.
Divide it out before applying the relative norm to the q-th power ideal.
-/

@[expose] public section
namespace Proofs.Beal.VariableThreeReal
open NumberField VariableRealFactor
open VariableRealUnit (UnitDetection)
noncomputable section
set_option maxHeartbeats 850000

variable {K : Type*} [Field K] [NumberField K] {p q : ℕ}
variable [hp : Fact p.Prime] {z : K} (hz : IsPrimitiveRoot z p)
include hz

/-- The normalized linear factor generates a q-th power ideal upstairs. -/
theorem power_ideal (hpo : Odd p) (h3 : p ≠ 3) {a b c : ℤ} {e : ℕ} (hab : IsCoprime a b)
    (he : a^p+b^p = 3*c^q) (cases : e = 0 ∨ e = 1) (ram : e = 1 ↔ (p : ℤ) ∣ a+b) :
    ∃ (G : 𝓞 K) (I : Ideal (𝓞 K)),
      (a : 𝓞 K) + b*hz.toInteger = (hz.toInteger-1)^e * G ∧
      I^q = Ideal.span {G} := by
  obtain ⟨G,hG,hπ⟩ := VariableRealFactor.normalize hz hpo hab cases ram
  let t := hz.toInteger
  let π := t-1
  let B : 𝓞 K := b*t
  let E := ∑ i ∈ Finset.range p, (a : 𝓞 K)^i * (-B)^(p-1-i)
  have hz' : t^p = 1 := hz.toInteger_isPrimitiveRoot.pow_eq_one
  have hE : ((a : 𝓞 K)+B)*E = 3*(c : 𝓞 K)^q := by
    have h : (a : 𝓞 K)^p + (b : 𝓞 K)^p = 3*(c : 𝓞 K)^q := by exact_mod_cast he
    rw [← h, mul_comm]
    simpa [E,B,hpo.neg_pow,mul_pow,hz'] using geom_sum₂_mul (a : 𝓞 K) (-B) p
  have hprod : G * (π^e*E) = 3*(c : 𝓞 K)^q := by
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

  have g3 : IsCoprime G 3 :=
    (VariableThreeQuotient.linear_coprime hpo h3 hz hab he).of_isCoprime_of_dvd_left
      (hG ▸ dvd_mul_left _ _)
  obtain ⟨D,hD⟩ := g3.symm.dvd_of_dvd_mul_left (show (3 : 𝓞 K) ∣ G * (π^e*E) by
    rw [hprod]
    exact dvd_mul_right _ _)
  have eqD : G * D = (c : 𝓞 K)^q := by
    apply mul_left_cancel₀ (by norm_num : (3 : 𝓞 K) ≠ 0)
    rw [mul_left_comm,←hD,hprod]
  have copD : IsCoprime G D := cop.of_isCoprime_of_dvd_right
    (show D ∣ π^e*E by rw [hD]; exact dvd_mul_left _ _)
  have gcd := Ideal.isCoprime_iff_gcd.mp ((Ideal.isCoprime_span_singleton_iff _ _).mpr copD)
  have eq : Ideal.span {G} * Ideal.span {D} = (Ideal.span {(c : 𝓞 K)})^q := by
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow, eqD]
  obtain ⟨I,hI⟩ := exists_associated_pow_of_mul_eq_pow (gcd ▸ isUnit_one) eq
  exact ⟨G,I,hG,associated_iff_eq.mp hI⟩


variable [IsCMField K]

theorem quadratic_ne_zero (hpo : Odd p) {a b c : ℤ} (he : a^p+b^p = 3*c^q) (hc : c ≠ 0) :
    quadratic hz a b ≠ 0 := by
  intro h
  rw [quadratic_norm, Algebra.intNorm_eq_zero] at h
  exact VariableThreeQuotient.linear_ne hpo hz he hc (congrArg (algebraMap (𝓞 K) K) h)

/-- Principalize the norm of the ideal root to obtain the real unit factor. -/
theorem unit_representation (hpo : Odd p) (h3 : p ≠ 3) (classes : NormClasses q K) {a b c : ℤ}
    {e : ℕ} (hab : IsCoprime a b) (he : a^p+b^p = 3*c^q)
    (cases : e = 0 ∨ e = 1) (ram : e = 1 ↔ (p : ℤ) ∣ a+b) :
    ∃ (ε : (O K)ˣ) (w : O K), quadratic hz a b = (delta hz)^e * ((ε : O K)*w^q) := by
  obtain ⟨G,I,hG,hI⟩ := power_ideal hz hpo h3 hab he cases ram
  obtain ⟨w,hw⟩ := classes I (hI ▸ ⟨G,rfl⟩)
  have h := congrArg (Ideal.relNorm (O K)) hI
  rw [map_pow, hw, Ideal.span_singleton_pow, Ideal.relNorm_singleton] at h
  obtain ⟨ε,hε⟩ := Ideal.span_singleton_eq_span_singleton.mp h
  refine ⟨ε,w,?_⟩
  rw [quadratic_norm,hG,map_mul,map_pow,← hε,mul_comm (w^q),delta]

variable [Fact q.Prime]

theorem unramified_root (hpo : Odd p) (h3 : p ≠ 3) (cop : q.Coprime p)
    (classes : NormClasses q K) (detect : UnitDetection q K)
    {k m : ℕ} (hk : (p-1)*k = 1+q*m)
    {a b c : ℤ} (hab : IsCoprime a b) (he : a^p+b^p = 3*c^q)
    (hs : ¬ (p : ℤ) ∣ a+b) (hd : (q : ℤ)^2 ∣ a+b) (hu : ¬ (q : ℤ) ∣ a*b) :
    ∃ y : O K, (p : O K)^(2*k) * quadratic hz a b = delta hz * y^q := by
  obtain ⟨ε,w,hQ⟩ := unit_representation hz hpo h3 classes hab he (e:=0) (.inl rfl) (by simp [hs])
  rw [pow_zero,one_mul] at hQ
  obtain ⟨v,hv⟩ := ramification_scale hz
  apply VariableRealUnit.diagonal_root hz cop detect (ε := v^k*ε) (w := (delta hz)^m*w) (2*k) hd hu
  rw [hQ,pow_mul,← hv,mul_pow,← pow_mul,hk,pow_add,pow_one,
    Units.val_mul,Units.val_pow_eq_pow_val,mul_pow ((delta hz)^m),← pow_mul,Nat.mul_comm m q]
  ring

theorem ramified_root (hpo : Odd p) (h3 : p ≠ 3) (cop : q.Coprime p)
    (classes : NormClasses q K) (detect : UnitDetection q K)
    {a b c : ℤ} (hab : IsCoprime a b) (he : a^p+b^p = 3*c^q)
    (hs : (p : ℤ) ∣ a+b) (hd : (q : ℤ)^2 ∣ a+b) (hu : ¬ (q : ℤ) ∣ a*b) :
    ∃ y : O K, quadratic hz a b = delta hz * y^q := by
  obtain ⟨ε,w,hQ⟩ := unit_representation hz hpo h3 classes hab he (e:=1) (.inr rfl) (by simp [hs])
  simpa only [pow_zero,one_mul] using
    VariableRealUnit.diagonal_root hz cop detect (ε:=ε) (w:=w) 0 hd hu (by simpa using hQ)

#print axioms power_ideal
#print axioms quadratic_ne_zero
#print axioms unit_representation
#print axioms unramified_root
#print axioms ramified_root

end
end Proofs.Beal.VariableThreeReal
