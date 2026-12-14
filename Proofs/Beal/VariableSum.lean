module

public import Proofs.Beal.VariableFrobenius
public import Proofs.Beal.VariableQuotient
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-! # Rational descent for the signed signature (p,p,q)

Extract the sum and the complementary factor simultaneously. The conductor
appears to the first power in the complementary factor when it divides
the sum. This accounts for the correction p^(q−1) in the sum. Combining
with the conjugate quotient leaves two alternatives at q.
-/

@[expose] public section
namespace Proofs.Beal.VariableSum

open NumberField VariableQuotient VariableSlope

/-- The complementary factor, also defined when a+b vanishes. -/
def cofactor (p : ℕ) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range p, a^i * (-b)^(p-1-i)

theorem factor_sum {p : ℕ} (ho : Odd p) (a b : ℤ) :
    (a+b) * cofactor p a b = a^p + b^p := by
  rw [mul_comm]
  simpa [cofactor,ho.neg_pow] using geom_sum₂_mul a (-b) p

variable {p q : ℕ} [hpP : Fact p.Prime]

private theorem split_cofactor (hpo : Odd p) {a b : ℤ} (hab : IsCoprime a b) :
    ∃ (e : ℕ) (V : ℤ), (e = 0 ∨ e = 1) ∧ (e = 1 ↔ (p : ℤ) ∣ a + b) ∧
      cofactor p a b = (p : ℤ) ^ e * V ∧ IsCoprime ((p : ℤ) ^ e * (a + b)) V := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpP.out
  have ha : IsCoprime (a + b) a := by simpa using hab.symm.mul_add_left_left 1
  have common {d : ℤ} (hd : d ∣ a + b) (hv : d ∣ cofactor p a b) : d ∣ (p : ℤ) := by
    have dq := (dvd_geom_sum₂_iff_of_dvd_sub'
      (by simpa using hd : d ∣ a - -b)).mp hv
    exact (ha.of_isCoprime_of_dvd_left hd).pow_right.dvd_of_dvd_mul_right dq
  by_cases hs : (p : ℤ) ∣ a + b
  · have hsub : (p : ℤ) ∣ a - -b := by simpa using hs
    have mult : emultiplicity (p : ℤ) (cofactor p a b) = 1 :=
      emultiplicity_geom_sum₂_eq_one (p := p) hp hpo hsub
        (hp.coprime_iff_not_dvd.mp (ha.of_isCoprime_of_dvd_left hs))
    obtain ⟨V, hV⟩ := (show (p : ℤ) ∣ cofactor p a b from dvd_geom_sum₂_self hsub)
    have copP : IsCoprime (p : ℤ) V := by
      apply hp.coprime_iff_not_dvd.mpr
      rintro ⟨k, hk⟩
      apply not_pow_dvd_of_emultiplicity_lt
        (show emultiplicity (p : ℤ) (cofactor p a b) < (2 : ℕ) by rw [mult]; decide)
      exact ⟨k, by rw [hV, hk]; ring⟩
    have copS : IsCoprime (a + b) V := by
      apply isRelPrime_iff_isCoprime.mp
      intro d hd hdiv
      exact copP.isUnit_of_dvd' (common hd (hdiv.trans (hV ▸ dvd_mul_left V (p : ℤ)))) hdiv
    exact ⟨1, V, .inr rfl, by simp [hs], by simpa using hV,
      by simpa only [pow_one] using copP.mul_left copS⟩
  · have cop := (hp.coprime_iff_not_dvd.mpr hs).symm
    refine ⟨0, cofactor p a b, .inl rfl, by simp [hs], by simp, ?_⟩
    rw [pow_zero, one_mul]
    apply isRelPrime_iff_isCoprime.mp
    exact fun _ hd hv => cop.isUnit_of_dvd' hd (common hd hv)

/-- Both signed roots and the conductor valuation for any odd exponent q. -/
theorem integer_factors (hpo : Odd p) (hqo : Odd q) {a b c : ℤ}
    (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a ^ p + b ^ p = c ^ q) (hc : c ≠ 0) :
    IsCoprime a b ∧ ∃ (e : ℕ) (u v : ℤ), (e = 0 ∨ e = 1) ∧
      a + b = (p : ℤ) ^ ((q-1) * e) * u ^ q ∧ (e = 1 ↔ (p : ℤ) ∣ a + b) ∧
      cofactor p a b = (p : ℤ) ^ e * v ^ q ∧ c = (p : ℤ) ^ e * u * v ∧
      u ≠ 0 ∧ v ≠ 0 ∧ IsCoprime ((p : ℤ)^e * (a+b)) v := by
  have hab := coprime_inputs hpP.out.ne_zero hg he
  obtain ⟨e, V, cases, ram, hV, cop⟩ := split_cofactor hpo hab
  have prod : ((p : ℤ) ^ e * (a + b)) * V = c ^ q := by
    rw [← he, ← factor_sum hpo, hV]
    ring
  obtain ⟨⟨w, hw⟩, v, hv⟩ := Int.eq_pow_of_mul_eq_pow_odd cop hqo prod
  have hp := Nat.prime_iff_prime_int.mp hpP.out
  have hd : (p : ℤ) ^ e ∣ w := by
    rcases cases with rfl | rfl
    · simp
    · rw [pow_one] at hw ⊢
      exact hp.dvd_of_dvd_pow (show (p : ℤ) ∣ w ^ q from ⟨a + b, hw.symm⟩)
  obtain ⟨u, hu⟩ := hd
  have hsum : a + b = (p : ℤ) ^ ((q-1) * e) * u ^ q := by
    apply mul_left_cancel₀ (pow_ne_zero e hp.ne_zero)
    rw [hw, hu, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, Nat.mul_comm e q,
      show e + (q-1)*e = q*e by
        conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ q from hqo.pos),Nat.add_mul,one_mul]
        exact Nat.add_comm _ _]
  have heq : c = (p : ℤ) ^ e * u * v := by
    apply hqo.pow_injective
    change c ^ q = ((p : ℤ) ^ e * u * v) ^ q
    rw [← prod, hw, hu, hv, mul_pow ((p : ℤ) ^ e * u) v]
  refine ⟨hab, e, u, v, cases, hsum, ram, by rw [hV, hv], heq, ?_, ?_, ?_⟩
  · exact fun hz => hc (by rw [heq, hz]; simp)
  · exact fun hz => hc (by rw [heq, hz]; simp)
  · exact cop.of_isCoprime_of_dvd_right (hv ▸ dvd_pow_self _ hqo.pos.ne')

/-- Integer data needed by the real cyclotomic descent. -/
def Alternatives (p q : ℕ) (a b : ℤ) : Prop :=
  IsCoprime a b ∧ ∃ (e : ℕ) (u : ℤ), (e = 0 ∨ e = 1) ∧
    a+b = (p : ℤ)^((q-1)*e)*u^q ∧ (e = 1 ↔ (p : ℤ) ∣ a+b) ∧ u ≠ 0 ∧
    ((e = 0 ∧ (q : ℤ)^2 ∣ a*b ∧ ¬ (q : ℤ) ∣ u) ∨
     ((q : ℤ)^2 ∣ a+b ∧ (q : ℤ) ∣ u ∧ ¬ (q : ℤ) ∣ a*b))

/-- In the second branch the sum is divisible by q^q. In the first,
the conductor cannot divide the sum. -/
theorem Alternatives.divisibility {p q : ℕ} {a b : ℤ} (h : Alternatives p q a b) :
    (¬ (p : ℤ) ∣ a+b) ∧ (q : ℤ)^2 ∣ a*b ∨
    (q : ℤ)^q ∣ a+b ∧ ¬ (q : ℤ) ∣ a*b := by
  obtain ⟨_,e,u,_,hs,ram,_,h⟩ := h
  rcases h with ⟨rfl,hd,_⟩ | ⟨_,hu,hn⟩
  · exact .inl ⟨fun h => Nat.zero_ne_one (ram.mpr h),hd⟩
  · rw [hs]
    exact .inr ⟨dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hu q) _,hn⟩

variable [hqP : Fact q.Prime]

omit hpP in
/-- In particular, these alternatives rule out the first case q ∤ abc. -/
theorem Alternatives.dvd_product {a b c : ℤ} (h : Alternatives p q a b)
    (hpo : Odd p) (he : a^p+b^p = c^q) : (q : ℤ) ∣ a*b*c := by
  rcases h.divisibility with ⟨_,hd⟩ | ⟨hd,_⟩
  · exact dvd_mul_of_dvd_left ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd) _
  · have hs := (dvd_pow_self _ hqP.out.ne_zero).trans hd
    have hq := Nat.prime_iff_prime_int.mp hqP.out
    apply dvd_mul_of_dvd_right
    apply hq.dvd_of_dvd_pow (n := q)
    rw [← he, ← factor_sum hpo]
    exact dvd_mul_of_dvd_left hs _

variable {K : Type*} [Field K] [NumberField K]
variable [IsCyclotomicExtension {p} ℚ K]

/-- Only classes of ideals inverted by conjugation enter the rational sieve. -/
theorem integer_branches [IsCMField K] (h : q < p) (hl : 2 < q)
    (ht : ScalarTests p q) (classes : NoInvertedClasses q K)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^p+b^p = c^q) (hc : c ≠ 0) : Alternatives p q a b := by
  have hpo := hpP.out.odd_of_ne_two (hl.trans h).ne'
  have hqo := hqP.out.odd_of_ne_two hl.ne'
  obtain ⟨hab,e,u,_,cases,hs,ram,_,_,hu,_⟩ := integer_factors hpo hqo hg he hc
  have hz := IsCyclotomicExtension.zeta_spec p ℚ K
  have cop := (Nat.coprime_primes hqP.out hpP.out).mpr h.ne
  have hy := quotient_power hpo hqo cop hz classes hg he hc
  exact ⟨hab,e,u,cases,hs,ram,hu,VariableFrobenius.integer_branches hz h hl ht hab cases he hs hy⟩

/-- Full cyclotomic class-number version of the rational sieve. -/
theorem integer_branches_of_classNumber (h : q < p) (hl : 2 < q) (ht : ScalarTests p q)
    (classes : ¬ q ∣ classNumber K) {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^p+b^p = c^q) (hc : c ≠ 0) : Alternatives p q a b := by
  let : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p,rfl,hl.trans h⟩
  exact integer_branches h hl ht
    (NoInvertedClasses.of_coprime (hqP.out.coprime_iff_not_dvd.mpr classes)) hg he hc

#print axioms factor_sum
#print axioms integer_factors
#print axioms Alternatives.divisibility
#print axioms Alternatives.dvd_product
#print axioms integer_branches
#print axioms integer_branches_of_classNumber

end Proofs.Beal.VariableSum
