module

public import Proofs.Beal.VariableOrbitZeta
public import Proofs.Beal.SeventeenLogDistribution
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

/-! # The even and odd primitive products at general semiprime level

Use character fibers to count parity and imprimitive levels. No
primitive roots or discrete logarithm tables need to be specified.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitParity

open Finset DirichletCharacter ZMod NumberField
open VariableOrbitZeta (Character primitiveL)
open SeventeenLogDistribution (logSum)
open SeventeenParityValues (firstBernoulli even_norm odd_norm)
open scoped Classical ComplexConjugate
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 5700000
set_option exponentiation.threshold 2048

def oddChars (N : ℕ) [NeZero N] := univ.filter (fun χ : Character N => χ.Odd)
def evenChars (N : ℕ) [NeZero N] := univ.filter (fun χ : Character N => χ ≠ 1 ∧ χ.Even)

variable {N : ℕ} [NeZero N]

def primitiveBernoulli (χ : Character N) : ℂ :=
  @firstBernoulli χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter

def primitiveLog (χ : Character N) : ℂ :=
  @logSum χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter

theorem odd_count (hN : 2<N) : (oddChars N).card = N.totient/2 := by
  let : Fact (2<N) := ⟨hN⟩
  have ord : orderOf (-1 : ZMod N) = 2 :=
    orderOf_eq_prime (by norm_num) ZMod.neg_one_ne_one
  have val := SeventeenCharacterEulerFactors.value_count (a:=(-1:ZMod N))
    (by simp) (u:= -1) (by rw [ord]; norm_num)
  rw [ord] at val
  exact val

theorem partition (N : ℕ) [NeZero N] :
    Disjoint (oddChars N) (evenChars N) ∧
      oddChars N ∪ evenChars N = univ.erase (1 : Character N) := by
  constructor
  · apply disjoint_left.mpr
    intro χ ho he
    exact χ.not_even_and_odd ⟨(mem_filter.mp he).2.2,(mem_filter.mp ho).2⟩
  · ext χ
    simp only [oddChars,evenChars,mem_union,mem_filter,mem_univ,true_and,mem_erase,and_true]
    exact ⟨fun h => h.elim (fun o eq => χ.not_even_and_odd ⟨eq ▸ even_one,o⟩) And.left,
      fun hn => χ.even_or_odd.elim (fun e => Or.inr ⟨hn,e⟩) Or.inl⟩

theorem even_count (hN : 2<N) : (evenChars N).card = N.totient/2 - 1 := by
  have sizes := congrArg Finset.card (partition N).2
  rw [card_union_of_disjoint (partition N).1, odd_count hN, card_erase_of_mem (mem_univ _), card_univ,
    ← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity] at sizes
  obtain ⟨t,ht⟩ := Nat.totient_even hN
  omega

/-- Characters whose conductor divides m are exactly the characters lifted from m. -/
theorem lifted_count {m : ℕ} [NeZero m] (hm : m ∣ N) :
    (univ.filter (fun χ : Character N => χ.conductor ∣ m)).card = m.totient := by
  let f := DirichletCharacter.changeLevel (R:=ℂ) hm
  have e : univ.filter (fun χ : Character N => χ.conductor ∣ m) = univ.image f := by
    ext χ
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      obtain ⟨_,ψ,eq⟩ := (mem_conductorSet_iff_conductor_dvd χ hm).mpr h
      exact ⟨ψ,eq.symm⟩
    · rintro ⟨ψ,rfl⟩
      change ((DirichletCharacter.changeLevel hm) ψ).conductor ∣ m
      rw [conductor_changeLevel]
      exact ψ.conductor_dvd_level
  rw [e,card_image_of_injective _ (changeLevel_injective hm),card_univ,
    ←Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]

private theorem missing {m : ℕ} [NeZero m] (hm : m ∣ N) (a : ℕ) :
    (∏ χ : Character N, if ¬ χ.conductor ∣ m then a else 1) = a^(N.totient - m.totient) := by
  have count := card_filter_add_card_filter_not
    (s:=univ) (fun χ : Character N => χ.conductor ∣ m)
  rw [lifted_count hm,card_univ,←Nat.card_eq_fintype_card,
    card_eq_totient_of_hasEnoughRootsOfUnity] at count
  rw [←Finset.prod_filter (fun χ : Character N => ¬ χ.conductor ∣ m) (fun _ => a),prod_const]
  congr 1
  omega

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

private theorem level {m : ℕ} (hne : p≠q) (hm : m ∣ p*q) :
    m = (if ¬ m ∣ q then p else 1) * (if ¬ m ∣ p then q else 1) := by
  have pq : ¬p ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h)
  have qp : ¬q ∣ p := fun h => hne ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp h).symm
  by_cases e : p ∣ m
  · obtain ⟨t,rfl⟩ := e
    rcases (Nat.dvd_prime hq.out).mp (Nat.dvd_of_mul_dvd_mul_left hp.out.pos hm) with rfl|ht
    · simp [pq]
    · subst t
      simp only [ite_eq_left (show ¬p*q ∣ q from fun h => pq ((dvd_mul_right p q).trans h)),
        ite_eq_left (show ¬p*q ∣ p from fun h => qp ((dvd_mul_left q p).trans h))]
  · rcases (Nat.dvd_prime hq.out).mp
      ((hp.out.coprime_iff_not_dvd.mpr e).symm.dvd_mul_left.mp hm) with rfl|rfl
    · simp
    · simp [qp]

theorem conductor_product (h : N=p*q) (hne : p≠q) :
    (∏ χ : Character N, χ.conductor) = p^(N.totient-q.totient) * q^(N.totient-p.totient) := by
  rw [←missing (show q ∣ N from h ▸ dvd_mul_left q p) p,
      ←missing (show p ∣ N from h ▸ dvd_mul_right p q) q,←prod_mul_distrib]
  exact prod_congr rfl fun χ _ => level hne (h ▸ χ.conductor_dvd_level)

private theorem log_inverse {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) :
    logSum ψ⁻¹ = conj (logSum ψ) := by
  rw [logSum,logSum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul,Complex.conj_ofReal,←MulChar.star_apply']
  rfl

private theorem bernoulli_inverse {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) :
    firstBernoulli ψ⁻¹ = conj (firstBernoulli ψ) := by
  rw [firstBernoulli,firstBernoulli,map_div₀,map_sum,map_natCast]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [map_mul,map_natCast,←MulChar.star_apply']
  rfl

omit [NeZero N] in
private theorem primitive_sign (χ : Character N) :
    χ.primitiveCharacter (-1) = χ (-1) := by
  simpa only [Int.cast_neg,Int.cast_one] using
    χ.primitiveCharacter_apply_of_isCoprime (a:=(-1:ℤ)) ⟨-1,0,by norm_num⟩

private theorem even_value (χ : Character N) (hn : χ ≠ 1) (he : χ.Even) :
    Real.sqrt χ.conductor * ‖primitiveL χ 1‖ = ‖primitiveLog χ‖ := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have parity : χ.primitiveCharacter⁻¹.Even := by
    change χ.primitiveCharacter⁻¹ (-1) = 1
    rw [MulChar.inv_apply_eq_inv',primitive_sign,show χ (-1)=1 from he,inv_one]
  have eq := even_norm (fun eq => hn (eq_one_iff_conductor_eq_one.mpr eq))
    χ.primitiveCharacter_isPrimitive.inv parity
  rw [inv_inv] at eq
  change _ = ‖logSum χ.primitiveCharacter⁻¹‖ at eq
  rw [log_inverse,RCLike.norm_conj] at eq
  exact eq

private theorem odd_value (χ : Character N) (ho : χ.Odd) :
    Real.sqrt χ.conductor * ‖primitiveL χ 1‖ = Real.pi * ‖primitiveBernoulli χ‖ := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hn : χ ≠ 1 := fun eq => χ.not_even_and_odd ⟨eq ▸ even_one,ho⟩
  have parity : χ.primitiveCharacter⁻¹.Odd := by
    change χ.primitiveCharacter⁻¹ (-1) = -1
    rw [MulChar.inv_apply_eq_inv',primitive_sign,show χ (-1)= -1 from ho,inv_neg,inv_one]
  have eq := odd_norm (fun eq => hn (eq_one_iff_conductor_eq_one.mpr eq))
    χ.primitiveCharacter_isPrimitive.inv parity
  rw [inv_inv,bernoulli_inverse,RCLike.norm_conj] at eq
  exact eq


private theorem roots_product (h : N=p*q) (hne : p≠q) :
    (∏ χ ∈ univ.erase (1 : Character N), Real.sqrt χ.conductor) =
      Real.sqrt ((p:ℝ)^(N.totient-q.totient) * (q:ℝ)^(N.totient-p.totient)) := by
  have all : (∏ χ : Character N, (χ.conductor:ℝ)) =
      (p:ℝ)^(N.totient-q.totient) * (q:ℝ)^(N.totient-p.totient) := by
    exact_mod_cast conductor_product h hne
  have remove := mul_prod_erase univ (fun χ : Character N => (χ.conductor:ℝ)) (mem_univ 1)
  simp only [conductor_one,Nat.cast_one,one_mul] at remove
  rw [←Real.sqrt_prod _ (fun _ _ => by positivity),remove,all]

theorem parity_product (h : N=p*q) (hne : p≠q) (hN : 2<N) :
    Real.sqrt ((p:ℝ)^(N.totient-q.totient) * (q:ℝ)^(N.totient-p.totient)) *
        (∏ χ ∈ univ.erase (1:Character N), ‖primitiveL χ 1‖) =
      Real.pi^(N.totient/2) * (∏ χ ∈ oddChars N, ‖primitiveBernoulli χ‖) *
        (∏ χ ∈ evenChars N, ‖primitiveLog χ‖) := by
  let f (χ : Character N) := Real.sqrt χ.conductor * ‖primitiveL χ 1‖
  have odds : ∏ χ ∈ oddChars N, f χ =
      Real.pi^(N.totient/2) * ∏ χ ∈ oddChars N, ‖primitiveBernoulli χ‖ := by
    rw [←odd_count hN, ←prod_const, ←prod_mul_distrib]
    exact prod_congr rfl (fun χ h => odd_value χ (mem_filter.mp h).2)
  have evens : ∏ χ ∈ evenChars N, f χ = ∏ χ ∈ evenChars N, ‖primitiveLog χ‖ :=
    prod_congr rfl (fun χ h => even_value χ (mem_filter.mp h).2.1 (mem_filter.mp h).2.2)
  calc
    _ = ∏ χ ∈ univ.erase (1:Character N), f χ := by
      rw [←roots_product h hne, ←prod_mul_distrib]
    _ = _ := by rw [←(partition N).2, prod_union (partition N).1, odds, evens]

/-- The residue formula with computational exponents and no totient evaluation. -/
theorem residue (h : N=p*q) (hne : p≠q) (hN : 2<N) :
    Real.sqrt ((p:ℝ)^((p-1)*(q-1)-(q-1)) * (q:ℝ)^((p-1)*(q-1)-(p-1))) *
        dedekindZeta_residue (CyclotomicField N ℚ) =
      Real.pi^((p-1)*(q-1)/2) * (∏ χ ∈ oddChars N, ‖primitiveBernoulli χ‖) *
        (∏ χ ∈ evenChars N, ‖primitiveLog χ‖) := by
  have cop := (Nat.coprime_primes hp.out hq.out).mpr hne
  have hs : Squarefree N := by
    rw [h,Nat.squarefree_mul cop]
    exact ⟨hp.out.squarefree,hq.out.squarefree⟩
  have tot : N.totient=(p-1)*(q-1) := by
    rw [h,Nat.totient_mul cop,Nat.totient_prime hp.out,Nat.totient_prime hq.out]
  have eq := parity_product h hne hN
  rw [←VariableOrbitZeta.residue_magnitude hs,tot,Nat.totient_prime hp.out,
    Nat.totient_prime hq.out] at eq
  exact eq

#print axioms residue
#print axioms odd_count
#print axioms even_count
#print axioms lifted_count
#print axioms conductor_product
#print axioms parity_product
end
end Proofs.Beal.VariableOrbitParity
