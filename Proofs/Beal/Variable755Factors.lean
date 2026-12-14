module

public import Proofs.Beal.Variable755Euler
public import Proofs.Beal.Variable755Parity
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic

/-! # Euler polynomials for the 24 tame characters at conductor 755

The 25th powers of arbitrary characters are trivial at 601. Translation by
these powers proves orthogonality away from the kernel of the 25th power map
on the residue group. At the ramified primes, count the actual conductors
and use their primitive values.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Factors

open Finset DirichletCharacter
open Variable755Field (Character)
open Variable755Euler Variable755Parity
open Polynomial (nthRootsFinset mem_nthRootsFinset)
open scoped Classical Variable755Field
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

private theorem orthogonal {a : ZMod 755} (ne : a^25 ≠ 1) :
    ∑ χ : Character, χ.1 a = 0 := by
  obtain ⟨ψ,hψ⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ ne
  have pow (x : ZMod 755) : (ψ^25) x = ψ (x^25) := by
    rw [MulChar.pow_apply' ψ (by decide : 25 ≠ 0),map_pow]
  have fix : (ψ^25) 601 = 1 := by
    rw [pow,show (601:ZMod 755)^25=1 by decide,map_one]
  let f : Character → Character := fun χ => ⟨ψ^25*χ.1,by rw [MulChar.mul_apply,fix,χ.property,mul_one]⟩
  have inj : Function.Injective f := by
    intro χ χ' eq
    have he : ψ^25*χ.1 = ψ^25*χ'.1 := congrArg Subtype.val eq
    exact Subtype.ext (mul_left_cancel he)
  refine eq_zero_of_mul_eq_self_left hψ ?_
  simp only [mul_sum,←pow,←MulChar.mul_apply]
  exact Fintype.sum_bijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩) _ _ (fun _ => rfl)

private theorem period (χ : Character) {a : ZMod 755} (ha : IsUnit a) :
    χ.1 a ^ orderOf (a^25) = 1 := by
  have h₁ : (χ.1 a ^ orderOf (a^25))^25 = 1 := by
    rw [pow_right_comm,←map_pow,←map_pow,pow_orderOf_eq_one,map_one]
  have h₂ : (χ.1 a ^ orderOf (a^25))^12 = 1 := by
    rw [unit_value χ ha,pow_right_comm, pow_right_comm characterRoot _ 12,
      root_order.pow_eq_one,one_pow,one_pow]
  rw [←orderOf_eq_one_iff,←Nat.dvd_one,←(show Nat.gcd 25 12 = 1 by decide)]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h₁) (orderOf_dvd_of_pow_eq_one h₂)

/-- Orthogonality computes the number of evaluations at each root of unity. -/
private theorem value_count {a : ZMod 755} (ha : IsUnit a) {u : ℂ}
    (hu : u^(orderOf (a^25))=1) :
    (univ.filter (fun χ : Character => χ.1 a=u)).card = 24 / orderOf (a^25) := by
  let f := orderOf (a^25)
  have hf : 0 < f := (ha.pow 25).isOfFinOrder.orderOf_pos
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
    · simp only [pow_zero,sum_const,card_univ,nsmul_eq_mul,mul_one,Variable755Parity.card]
    · intro k hk hzero
      have ne : (a^k)^25 ≠ 1 := by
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

private theorem unit_factor {a : ZMod 755} (ha : IsUnit a) (T : ℂ) :
    (∏ χ : Character, (1-χ.1 a*T)) =
      (1-T^(orderOf (a^25)))^(24 / orderOf (a^25)) := by
  let f := orderOf (a^25)
  have hf : 0 < f := (ha.pow 25).isOfFinOrder.orderOf_pos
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

private def slots (p : ℕ) (b : Parameter) : Multiset ℕ :=
  if p.Coprime (level b) then {exponent b p} else 0

private def evaluate (T : ℂ) (s : Multiset ℕ) : ℂ :=
  (s.map fun k => 1-characterRoot^k*T).prod

private theorem pooled (p : ℕ) (T : ℂ) (s : Finset Parameter) :
    (∏ b ∈ s, evaluate T (slots p b)) = evaluate T (∑ b ∈ s, slots p b) := by
  induction s using Finset.induction_on with
  | empty => simp [evaluate]
  | insert a s h ih =>
    rw [prod_insert h,sum_insert h,ih]
    simp [evaluate]

private theorem cubic (T : ℂ) :
    (1-T)*(1-characterRoot^4*T)*(1-characterRoot^8*T) = 1-T^3 := by
  have hn : characterRoot^4 ≠ 1 := fun h =>
    (by decide : ¬12 ∣ 4) (root_order.dvd_of_pow_eq_one _ h)
  have q : characterRoot^8 + characterRoot^4 + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination root_order.pow_eq_one
  linear_combination (T^2-T)*q + (T^2-T^3)*root_order.pow_eq_one

private theorem ramified {p : ℕ} (hp : p=5 ∨ p=151) (T : ℂ) :
    (∏ χ : Character, (1-χ.1.primitiveCharacter (p : ZMod χ.1.conductor)*T)) =
      (1-T^(degree p)) ^ (24/(ramification p*degree p)) := by
  have small : p < 755 := by omega
  calc
    _ = ∏ b : Parameter, evaluate T (slots p b) := by
      apply Fintype.prod_equiv parameter
      intro χ
      by_cases hc : p.Coprime (level (parameter χ))
      · rw [primitive_value χ small (by rw [conductor_eq]; exact hc)]
        rw [slots, ite_eq_left hc]
        simp [evaluate]
      · have zero : χ.1.primitiveCharacter (p : ZMod χ.1.conductor) = 0 := by
          rw [MulChar.apply_eq_zero_iff,ZMod.isUnit_iff_coprime,conductor_eq]
          exact hc
        simp [slots,hc,evaluate,zero]
    _ = _ := by
      rw [pooled]
      rcases hp with rfl|rfl
      · have cert : (∑ b : Parameter, slots 5 b) = {0,4,8,0,4,8} := by decide +kernel
        rw [cert]
        change _ = (1-T^3)^2
        rw [←cubic T]
        simp [evaluate]
        ring
      · have cert : (∑ b : Parameter, slots 151 b) = {0,0,0,0} := by decide +kernel
        rw [cert]
        change _ = (1-T^1)^4
        simp [evaluate]
        ring

/-- The product uses each character's primitive conductor, including at 5 and 151. -/
theorem primitive_polynomial (p : ℕ) [hp : Fact p.Prime] (T : ℂ) :
    (∏ χ : Character, (1-χ.1.primitiveCharacter (p : ZMod χ.1.conductor)*T)) =
      (1-T^(degree p)) ^ (24/(ramification p*degree p)) := by
  by_cases h5 : p=5
  · exact ramified (.inl h5) T
  by_cases h151 : p=151
  · exact ramified (.inr h151) T
  have cop : p.Coprime 755 := hp.out.coprime_iff_not_dvd.mpr fun h => by
    rcases hp.out.dvd_mul.mp (show p ∣ 5*151 from h) with h|h
    · exact h5 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp h)
    · exact h151 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp h)
  have value (χ : Character) :
      χ.1.primitiveCharacter (p : ZMod χ.1.conductor) = χ.1 (p : ZMod 755) := by
    simpa only [Int.cast_natCast] using χ.1.primitiveCharacter_apply_of_isCoprime cop.isCoprime
  simp_rw [value]
  rw [unit_factor ((ZMod.isUnit_iff_coprime ..).mpr cop)]
  simp [degree,ramification,h5,h151]

#print axioms primitive_polynomial

end
end Proofs.Beal.Variable755Factors
