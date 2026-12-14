module

public import Proofs.Beal.VariableSplitLambdaPolynomial
public import Proofs.Beal.VariableSplitThirdChain
public import Mathlib.Algebra.Group.Hom.End
import Mathlib.Tactic

/-! # Exact conversion from powers of q to rotation differences

Only the vanishing of the orbit sum is assumed. In particular no
torsion-freeness or injectivity of the difference is needed.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitLambdaPower
open Polynomial Finset VariableSplitThirdChain
set_option maxHeartbeats 900000
set_option maxRecDepth 4500

variable {q : ℕ} [Fact q.Prime] {A : Type*} [AddCommGroup A]

theorem norm_zero (r : AddMonoid.End A)
    (h : ∀ x, ∑ i ∈ range q, r^[i] x = 0) :
    aeval r (cyclotomic q ℤ) = 0 := by
  rw [cyclotomic_prime,map_sum]
  simp only [map_pow,aeval_X]
  apply DFunLike.ext
  intro x
  have ev (n : ℕ) : (∑ i ∈ range n, r^i) x = ∑ i ∈ range n, r^[i] x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ,←ih]
      rfl
  exact (ev q).trans (h x)

theorem additive (r : AddMonoid.End A)
    (h : ∀ x, ∑ i ∈ range q, r^[i] x = 0) (m : ℕ) (x : A) :
    ∃ b : A, (fun y => y - r y)^[(q-1)*m] (((-1:ℤ)^m) • x + (r b - b)) =
      (q^m:ℕ) • x := by
  obtain ⟨H, hH⟩ := VariableSplitLambdaPolynomial.factor q m
  have e := map_dvd (aeval r) hH
  rw [norm_zero r h,zero_dvd_iff,map_sub,sub_eq_zero,map_mul,map_pow,map_sub,map_one,
    aeval_X,map_add,aeval_C,map_mul,map_sub,aeval_X,map_one,map_natCast] at e
  refine ⟨(aeval r H) x,?_⟩
  have ev := congrArg (fun f : AddMonoid.End A => f x) e
  exact ev

variable {J H : Type*} [CommGroup J] [CommGroup H]

theorem difference (ρ : J →* J) (h : ∀ x, ∏ i ∈ range q, ρ^[i] x = 1)
    (m : ℕ) (Q : J) :
    ∃ b : J, (D ρ)^[(q-1)*m] (Q^((-1:ℤ)^m) * (ρ b / b)) = Q^(q^m : ℕ) := by
  have ha (x : Additive J) : ∑ i ∈ range q, ρ.toAdditive^[i] x = 0 := by
    have e := congrArg Additive.ofMul (h x.toMul)
    rw [ofMul_prod] at e
    exact e
  obtain ⟨b,hb⟩ := additive ρ.toAdditive ha m (Additive.ofMul Q)
  exact ⟨b.toMul,congrArg Additive.toMul hb⟩

theorem convert_power (ρ : J →* J) (h : ∀ x, ∏ i ∈ range q, ρ^[i] x = 1)
    (χ : J →* H) (invariant : ∀ x, χ (ρ x) = χ x) (m : ℕ) (Q : J) :
    ∃ a : J, (D ρ)^[(q-1)*m] a = Q^(q^m : ℕ) ∧ χ a = χ Q ^ ((-1:ℤ)^m) := by
  obtain ⟨b,hb⟩ := difference ρ h m Q
  refine ⟨_,hb,?_⟩
  rw [map_mul,_root_.map_div,invariant,div_self',mul_one,map_zpow]

#print axioms norm_zero
#print axioms additive
#print axioms difference
#print axioms convert_power
end Proofs.Beal.VariableSplitLambdaPower
