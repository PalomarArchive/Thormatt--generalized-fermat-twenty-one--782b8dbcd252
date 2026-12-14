module

public import Proofs.Beal.VariableCoefficientSum
import all Proofs.Beal.VariableSum
import Mathlib.Tactic

/-! # The two rational factors with coefficient three

Every odd power is the identity modulo three. The coefficient therefore
occurs in the sum and can be removed there before extracting roots of
two coprime rational factors.
-/

@[expose] public section
namespace Proofs.Beal.VariableThreeSum
open VariableSum
variable {p q : ℕ} {a b c : ℤ}

theorem three_dvd (hpo : Odd p) (he : a^p+b^p = 3*c^q) : (3:ℤ) ∣ a+b := by
  have power (x : ZMod 3) : x^p = x := by
    have cases : x=0 ∨ x=1 ∨ x= -1 := by revert x; decide
    rcases cases with rfl | rfl | rfl
    · exact zero_pow hpo.pos.ne'
    · exact one_pow _
    · exact hpo.neg_one_pow
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  rw [Int.cast_add,←power (a:ZMod 3),←power (b:ZMod 3),
    ←Int.cast_pow,←Int.cast_pow,←Int.cast_add,he,Int.cast_mul]
  exact mul_eq_zero_of_left (by decide) _

variable [hpP : Fact p.Prime]

theorem integer_factors (hpo : Odd p) (hqo : Odd q)
    (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a ^ p + b ^ p = 3*c ^ q) (hc : c ≠ 0) :
    IsCoprime a b ∧ ∃ (e : ℕ) (u v : ℤ), (e = 0 ∨ e = 1) ∧
      a + b = 3 * (p : ℤ) ^ ((q-1) * e) * u ^ q ∧ (e = 1 ↔ (p : ℤ) ∣ a + b) ∧
      cofactor p a b = (p : ℤ) ^ e * v ^ q ∧ c = (p : ℤ) ^ e * u * v ∧
      u ≠ 0 ∧ v ≠ 0 ∧ IsCoprime ((p : ℤ)^e * (a+b)) v := by
  have prime : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)
  have hab := VariableCoefficientSum.coprime prime.squarefree hpP.out.two_le hg he
  obtain ⟨e,V,cases,ram,hV,cop⟩ := VariableSum.split_cofactor hpo hab
  obtain ⟨S,hS⟩ := three_dvd hpo he
  have prod : ((p : ℤ) ^ e * S) * V = c ^ q := by
    apply mul_left_cancel₀ prime.ne_zero
    rw [← he,← factor_sum hpo,hV,hS]
    ring
  have cop' : IsCoprime ((p : ℤ) ^ e * S) V :=
    cop.of_isCoprime_of_dvd_left (mul_dvd_mul_left _ (hS ▸ dvd_mul_left _ _))
  obtain ⟨⟨w, hw⟩, v, hv⟩ := Int.eq_pow_of_mul_eq_pow_odd cop' hqo prod
  have hp := Nat.prime_iff_prime_int.mp hpP.out
  have hd : (p : ℤ) ^ e ∣ w := by
    rcases cases with rfl | rfl
    · simp
    · rw [pow_one] at hw ⊢
      exact hp.dvd_of_dvd_pow (show (p : ℤ) ∣ w ^ q from ⟨S, hw.symm⟩)
  obtain ⟨u, hu⟩ := hd
  have hsum : S = (p : ℤ) ^ ((q-1) * e) * u ^ q := by
    apply mul_left_cancel₀ (pow_ne_zero e hp.ne_zero)
    rw [hw, hu, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, Nat.mul_comm e q,
      show e + (q-1)*e = q*e by
        conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ q from hqo.pos),Nat.add_mul,one_mul]
        exact Nat.add_comm _ _]
  have heq : c = (p : ℤ) ^ e * u * v := by
    apply hqo.pow_injective
    change c ^ q = ((p : ℤ) ^ e * u * v) ^ q
    rw [← prod, hw, hu, hv, mul_pow ((p : ℤ) ^ e * u) v]
  refine ⟨hab,e,u,v,cases,by rw [hS,hsum,mul_assoc],ram,by rw [hV,hv],heq,?_,?_,?_⟩
  · exact fun hz => hc (by rw [heq, hz]; simp)
  · exact fun hz => hc (by rw [heq, hz]; simp)
  · exact cop.of_isCoprime_of_dvd_right (hv ▸ dvd_pow_self _ hqo.pos.ne')

#print axioms three_dvd
#print axioms integer_factors

end Proofs.Beal.VariableThreeSum
