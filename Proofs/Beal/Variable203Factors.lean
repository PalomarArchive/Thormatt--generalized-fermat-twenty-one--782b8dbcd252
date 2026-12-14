module

public import Proofs.Beal.Variable203Euler
public import Proofs.Beal.Variable203Parity
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic

/-! # Euler polynomials for the 24 tame characters at conductor 203

Seventh powers of arbitrary characters are trivial at 190. Translation by
these powers proves orthogonality away from the kernel of seventh powering
on the residue group. At the ramified primes, count the actual conductors
and use their primitive values.
-/

@[expose] public section
namespace Proofs.Beal.Variable203Factors

open Finset DirichletCharacter
open Variable203Field (Character)
open Variable203Euler Variable203Parity
open Polynomial (nthRootsFinset mem_nthRootsFinset)
open scoped Classical Variable203Field
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

private theorem orthogonal {a : ZMod 203} (ne : a^7 ≠ 1) :
    ∑ χ : Character, χ.1 a = 0 := by
  obtain ⟨ψ,hψ⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ ne
  have pow (x : ZMod 203) : (ψ^7) x = ψ (x^7) := by
    rw [MulChar.pow_apply' ψ (by decide : 7 ≠ 0),map_pow]
  have fix : (ψ^7) 190 = 1 := by
    rw [pow,show (190:ZMod 203)^7=1 by decide,map_one]
  let f : Character → Character := fun χ => ⟨ψ^7*χ.1,by rw [MulChar.mul_apply,fix,χ.property,mul_one]⟩
  have inj : Function.Injective f := by
    intro χ χ' eq
    have he : ψ^7*χ.1 = ψ^7*χ'.1 := congrArg Subtype.val eq
    exact Subtype.ext (mul_left_cancel he)
  refine eq_zero_of_mul_eq_self_left hψ ?_
  simp only [mul_sum,←pow,←MulChar.mul_apply]
  exact Fintype.sum_bijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩) _ _ (fun _ => rfl)

private theorem period (χ : Character) {a : ZMod 203} (ha : IsUnit a) :
    χ.1 a ^ orderOf (a^7) = 1 := by
  have h₁ : (χ.1 a ^ orderOf (a^7))^7 = 1 := by
    rw [pow_right_comm,←map_pow,←map_pow,pow_orderOf_eq_one,map_one]
  have h₂ : (χ.1 a ^ orderOf (a^7))^12 = 1 := by
    rw [unit_value χ ha,pow_right_comm, pow_right_comm characterRoot _ 12,
      root_order.pow_eq_one,one_pow,one_pow]
  rw [←orderOf_eq_one_iff,←Nat.dvd_one,←(show Nat.gcd 7 12 = 1 by decide)]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h₁) (orderOf_dvd_of_pow_eq_one h₂)

/-- Orthogonality computes the number of evaluations at each root of unity. -/
private theorem value_count {a : ZMod 203} (ha : IsUnit a) {u : ℂ}
    (hu : u^(orderOf (a^7))=1) :
    (univ.filter (fun χ : Character => χ.1 a=u)).card = 24 / orderOf (a^7) := by
  let f := orderOf (a^7)
  have hf : 0 < f := (ha.pow 7).isOfFinOrder.orderOf_pos
  have un : u ≠ 0 := by
    rintro rfl
    rw [zero_pow hf.ne'] at hu
    exact zero_ne_one hu
  have geo (χ : Character) :
      ∑ k ∈ range f, (χ.1 a/u)^k = if χ.1 a=u then (f:ℂ) else 0 := by
    by_cases eq : χ.1 a=u
    · simp [eq,un]
    · rw [ite_eq_right eq,geom_sum_eq (by simpa [div_eq_one_iff_eq un] using eq),
        div_pow,period χ ha,hu]
      simp
  have trace : ∑ k ∈ range f, ∑ χ : Character, (χ.1 a/u)^k = ((24:ℕ):ℂ) := by
    rw [sum_eq_single 0]
    · simp only [pow_zero,sum_const,card_univ,nsmul_eq_mul,mul_one,Variable203Parity.card]
    · intro k hk hzero
      have ne : (a^k)^7 ≠ 1 := by
        rw [pow_right_comm]
        intro h
        exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hzero) (mem_range.mp hk))
          (orderOf_dvd_iff_pow_eq_one.mpr h)
      simp_rw [div_pow,←map_pow]
      rw [←sum_div,orthogonal ne,zero_div]
    · simp [hf]
  rw [sum_comm] at trace
  simp_rw [geo] at trace
  have sumCard : (∑ χ : Character, if χ.1 a=u then (f:ℂ) else 0) =
      ((univ.filter (fun χ : Character => χ.1 a=u)).card:ℂ)*f := by
    rw [←Finset.sum_filter]
    simp
  rw [sumCard] at trace
  apply Nat.eq_div_of_mul_eq_right hf.ne'
  rw [mul_comm]
  exact_mod_cast trace

private theorem unit_factor {a : ZMod 203} (ha : IsUnit a) (T : ℂ) :
    (∏ χ : Character, (1-χ.1 a*T)) =
      (1-T^(orderOf (a^7)))^(24 / orderOf (a^7)) := by
  let f := orderOf (a^7)
  have hf : 0 < f := (ha.pow 7).isOfFinOrder.orderOf_pos
  let roots := nthRootsFinset f (1:ℂ)
  have covers (χ : Character) (_ : χ ∈ univ) : χ.1 a ∈ roots :=
    (mem_nthRootsFinset hf 1).mpr (period χ ha)
  rw [←prod_fiberwise_of_maps_to' covers (fun u : ℂ => 1-u*T)]
  have size (u : ℂ) (hu : u ∈ roots) :
      (∏ _χ ∈ univ.filter (fun χ : Character => χ.1 a=u), (1-u*T)) =
        (1-u*T)^(24/f) := by
    rw [prod_const,value_count ha ((mem_nthRootsFinset hf 1).mp hu)]
  rw [prod_congr rfl size,prod_pow]
  congr 1
  have prim := Complex.isPrimitiveRoot_exp f hf.ne'
  simpa only [one_pow] using (prim.pow_sub_pow_eq_prod_sub_mul (x:=1) (y:=T) hf).symm

private theorem ramified {p : ℕ} (hp : p=7 ∨ p=29) (T : ℂ) :
    (∏ χ : Character, (1-χ.1.primitiveCharacter (p : ZMod χ.1.conductor)*T)) =
      (1-T^(degree p)) ^ (24/(ramification p*degree p)) := by
  have small : p < 203 := by omega
  have logs : ∀ b : Parameter, p.Coprime (level b) → exponent b p = 0 := by
    rcases hp with rfl|rfl <;> decide +kernel
  have number : (univ.filter (fun b : Parameter => p.Coprime (level b))).card =
      24 / ramification p := by
    rcases hp with rfl|rfl <;> decide +kernel
  have d : degree p = 1 := by rcases hp with rfl|rfl <;> decide
  calc
    _ = ∏ b : Parameter, if p.Coprime (level b) then 1-T else 1 := by
      apply Fintype.prod_equiv parameter
      intro χ
      split_ifs with hc
      · rw [primitive_value χ small (by rw [conductor_eq]; exact hc),logs _ hc,pow_zero,one_mul]
      · have zero : χ.1.primitiveCharacter (p : ZMod χ.1.conductor) = 0 := by
          rw [MulChar.apply_eq_zero_iff,ZMod.isUnit_iff_coprime,conductor_eq]
          exact hc
        rw [zero,zero_mul,sub_zero]
    _ = _ := by rw [←prod_filter,prod_const,number,d,pow_one,mul_one]

/-- The product uses each character's primitive conductor, including at 7 and 29. -/
theorem primitive_polynomial (p : ℕ) [hp : Fact p.Prime] (T : ℂ) :
    (∏ χ : Character, (1-χ.1.primitiveCharacter (p : ZMod χ.1.conductor)*T)) =
      (1-T^(degree p)) ^ (24/(ramification p*degree p)) := by
  by_cases h7 : p=7
  · exact ramified (.inl h7) T
  by_cases h29 : p=29
  · exact ramified (.inr h29) T
  have cop : p.Coprime 203 := hp.out.coprime_iff_not_dvd.mpr fun h => by
    rcases hp.out.dvd_mul.mp (show p ∣ 7*29 from h) with h|h
    · exact h7 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp h)
    · exact h29 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp h)
  have value (χ : Character) :
      χ.1.primitiveCharacter (p : ZMod χ.1.conductor) = χ.1 (p : ZMod 203) := by
    simpa only [Int.cast_natCast] using χ.1.primitiveCharacter_apply_of_isCoprime cop.isCoprime
  simp_rw [value]
  rw [unit_factor ((ZMod.isUnit_iff_coprime ..).mpr cop)]
  simp [degree,ramification,h7,h29]

#print axioms primitive_polynomial

end
end Proofs.Beal.Variable203Factors
