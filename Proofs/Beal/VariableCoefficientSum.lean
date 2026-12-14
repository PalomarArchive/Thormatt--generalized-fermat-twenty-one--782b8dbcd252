module

public import Proofs.Beal.VariableSum
import all Proofs.Beal.VariableSum
import Mathlib.Tactic

/-! # Rational factorization with the conductor as coefficient

For a primitive solution of a^p + b^p = p c^q the sum always vanishes
modulo p. The single p in the cofactor cancels the coefficient, leaving
the sum and the normalized cofactor as coprime q-th powers.
-/

@[expose] public section
namespace Proofs.Beal.VariableCoefficientSum

open VariableSum
variable {p q : ℕ} {a b c : ℤ}

theorem coprime {D : ℤ} (sf : Squarefree D) (hp : 2 ≤ p)
    (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p + b^p = D*c^q) : IsCoprime a b := by
  let g : ℤ := Int.gcd a b
  have h : g^p ∣ D*c^q := by
    rw [← he]
    exact dvd_add (pow_dvd_pow_of_dvd (Int.gcd_dvd_left a b) p)
      (pow_dvd_pow_of_dvd (Int.gcd_dvd_right a b) p)
  have hc : IsCoprime g c := Int.isCoprime_iff_gcd_eq_one.mpr hg
  have div : g^p ∣ D := hc.pow_left.pow_right.dvd_of_dvd_mul_right h
  have hu : IsUnit g := sf g (by rw [←pow_two]; exact (pow_dvd_pow g hp).trans div)
  exact Int.isCoprime_iff_gcd_eq_one.mpr
    (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp
      (show g ∣ ((1:ℕ):ℤ) from isUnit_iff_dvd_one.mp hu)))

variable [hp : Fact p.Prime]

theorem ramified (he : a^p+b^p = (p:ℤ)*c^q) : (p:ℤ) ∣ a+b := by
  have h := congrArg (fun t : ℤ => (t : ZMod p)) he
  simp only [Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
    zero_mul,ZMod.pow_card] at h
  rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add]

theorem integer_factors (hpo : Odd p) (hqo : Odd q) (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^p+b^p=(p:ℤ)*c^q) (hc : c ≠ 0) :
    IsCoprime a b ∧ (p:ℤ) ∣ a+b ∧ ∃ u v : ℤ, a+b=u^q ∧
      cofactor p a b = (p:ℤ)*v^q ∧ c=u*v ∧ u≠0 ∧ v≠0 ∧ IsCoprime ((p:ℤ)*(a+b)) v := by
  have prime := Nat.prime_iff_prime_int.mp hp.out
  have hab := coprime prime.squarefree hp.out.two_le hg he
  have hs := ramified he
  obtain ⟨e,V,_,ram,hV,cop⟩ := VariableSum.split_cofactor hpo hab
  rw [ram.mpr hs,pow_one] at hV cop
  have eq : (a+b)*V = c^q := by
    apply mul_left_cancel₀ prime.ne_zero
    rw [mul_left_comm,← hV,factor_sum hpo,he]
  have hco : IsCoprime (a+b) V := cop.of_isCoprime_of_dvd_left (dvd_mul_left _ _)
  obtain ⟨⟨u,hu⟩,v,hv⟩ := Int.eq_pow_of_mul_eq_pow_odd hco hqo eq
  have e : c=u*v := hqo.pow_injective (by change c^q=(u*v)^q; rw [mul_pow,←hu,←hv,eq])
  refine ⟨hab,hs,u,v,hu,by rw [hV,hv],e,?_,?_,?_⟩
  · exact fun z => hc (by rw [e,z,zero_mul])
  · exact fun z => hc (by rw [e,z,mul_zero])
  · exact cop.of_isCoprime_of_dvd_right (hv ▸ dvd_pow_self _ hqo.pos.ne')

#print axioms coprime
#print axioms ramified
#print axioms integer_factors

end Proofs.Beal.VariableCoefficientSum
