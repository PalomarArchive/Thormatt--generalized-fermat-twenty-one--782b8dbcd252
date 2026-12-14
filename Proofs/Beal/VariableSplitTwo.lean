module

public import Proofs.Beal.VariableBinomial
import Mathlib.Tactic

/-! # The first digit of the rational unit two

At t = 1 the odd binomial calculation gives twice the Fermat quotient.
Taking the quotient over the integers lets us transport the identity to
any residue map of characteristic q.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitTwo

open Finset VariableCusp
variable {q g : ℕ} [hq : Fact q.Prime] {K : Type*} [Field K] [CharP K q]

/-- The Fermat quotient (2^(q-1)-1)/q reduces to the odd harmonic sum. -/
theorem quotient (K : Type*) [Field K] [CharP K q] (hg : 2*g+1=q) :
    ∃ a : ℤ, (2:ℤ)^(q-1) = 1 + q*a ∧
      (a:K) = ∑ j ∈ range (q/2), (↑(2*j+1):K)⁻¹ := by
  let π := Int.castRingHom K
  have ker (r : ℤ) : π r = 0 ↔ (q:ℤ) ∣ r := CharP.intCast_eq_zero_iff K q r
  obtain ⟨b,hb,db⟩ := odd_binomial hg ker 1
  have pos := hq.out.two_le
  have nt : (2:K) ≠ 0 := by
    rw [← Nat.cast_two, Ne, CharP.cast_eq_zero_iff K q]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  rw [sub_self,zero_pow hq.out.ne_zero,show (1:ℤ)+1=2 by decide,one_pow,mul_one] at hb
  have hp : (2:ℤ)^q = 2^(q-1)*2 := by
    rw [←pow_succ,Nat.sub_add_cancel hq.out.pos]
  rw [hp] at hb
  have hd : (q:ℤ) ∣ (2:ℤ)^(q-1)-1 := by
    apply (ker _).mp
    apply mul_right_cancel₀ nt
    have u := congrArg π hb
    rw [map_add,map_sub,map_zero,map_mul,map_ofNat,map_mul,map_natCast,CharP.cast_eq_zero K q,
      zero_mul] at u
    rw [map_sub,map_one,zero_mul]
    linear_combination -u
  obtain ⟨a,ha⟩ := hd
  have be : b = -2*a := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.out.ne_zero : (q:ℤ) ≠ 0)
    rw [←hb]
    linear_combination -2*ha
  refine ⟨a,by linear_combination ha,?_⟩
  rw [be,map_mul,map_neg,map_ofNat] at db
  simp only [map_one,one_pow,one_div] at db
  exact mul_left_cancel₀ (neg_ne_zero.mpr nt) db

/-- The same witness in any coefficient ring mapping to the residue field. -/
theorem lift {R : Type*} [CommRing R] (π : R →+* K) (hg : 2*g+1=q) :
    ∃ a : R, (2:R)^(q-1) = 1 + q*a ∧
      π a = ∑ j ∈ range (q/2), (↑(2*j+1):K)⁻¹ := by
  obtain ⟨a,eq,h⟩ := quotient K hg
  refine ⟨a,?_,by rw [map_intCast,h]⟩
  simpa using congrArg (Int.castRingHom R) eq

#print axioms quotient
#print axioms lift

end Proofs.Beal.VariableSplitTwo
