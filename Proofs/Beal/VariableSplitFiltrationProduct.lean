module

public import Proofs.Beal.VariableSplitFiltrationDeep
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic

/-! # Integral polynomial for the local cyclic product

Writing F(X)=G(−X) makes the coefficient identity below degree p
a convolution against the ordinary positive binomial coefficients.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationProduct
open Polynomial VariableSplitSymbolProduct VariableSplitFiltrationInertia
noncomputable section
set_option maxHeartbeats 1200000

variable {L : Type*} [Field L] {p : ℕ} {ξ x : L} {v : AddValuation L (WithTop ℚ)}

def Ok (v : AddValuation L (WithTop ℚ)) (F : L[X]) : Prop := ∀ n, 0≤v (F.coeff n)

variable {F H : L[X]}

theorem Ok.mul (a : Ok v F) (b : Ok v H) : Ok v (F*H) := by
  intro n
  rw [coeff_mul]
  apply v.map_le_sum
  intro i _
  rw [v.map_mul]
  exact add_nonneg (a _) (b _)

theorem Ok.one (v : AddValuation L (WithTop ℚ)) : Ok v 1 := by
  intro n
  simp only [coeff_one]
  split <;> simp

theorem Ok.pow (a : Ok v F) (k : ℕ) : Ok v (F^k) := by
  induction k with
  | zero => rw [pow_zero];exact Ok.one _
  | succ k ih => rw [pow_succ];exact ih.mul a

theorem Ok.prod {ι : Type*} {s : Finset ι} {f : ι → L[X]}
    (a : ∀ i, Ok v (f i)) : Ok v (∏ i∈s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty];exact Ok.one _
  | insert i s hi ih => rw [Finset.prod_insert hi];exact (a i).mul ih

def cyclic (p : ℕ) (ξ : L) : L[X] := ∏ i ∈ Finset.range p, (1+C (ξ^i)*X)^i

theorem integral (p : ℕ) (z : v ξ=0) : Ok v (cyclic p ξ) := by
  apply Ok.prod
  intro i
  apply Ok.pow
  intro k
  rw [coeff_add]
  apply v.map_le_add (Ok.one _ _)
  rw [coeff_C_mul,coeff_X]
  split <;> simp [v.map_pow,z]

theorem cyclic_eval (p : ℕ) (ξ x : L) : (cyclic p ξ).eval x = G p ξ (-x) := by
  simp [cyclic,G,eval_prod,sub_eq_add_neg]

theorem cyclic_zero (p : ℕ) (ξ : L) : (cyclic p ξ).coeff 0 = 1 := by
  simp [coeff_zero_eq_eval_zero,cyclic_eval,G]

theorem scale (F : L[X]) (ξ : L) (k : ℕ) :
    (F.comp (C ξ*X)).coeff k = ξ^k * F.coeff k := by
  induction F using Polynomial.induction_on' with
  | add a b i j => rw [add_comp,coeff_add,i,j,coeff_add,mul_add]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,
      mul_pow,←map_pow,←mul_assoc,←map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst k
      exact mul_comm _ _
    · rw [mul_zero]

variable [Infinite L] [Fact p.Prime]

theorem equation (prim : IsPrimitiveRoot ξ p) :
    (cyclic p ξ).comp (C ξ*X) * (1-(-X)^p) = cyclic p ξ * (1+X)^p := by
  apply Polynomial.funext
  intro x
  simpa [eval_comp,cyclic_eval] using shift prim (-x)

theorem recurrence (prim : IsPrimitiveRoot ξ p) {k : ℕ} (kp : k<p) :
    (ξ^k-1)*(cyclic p ξ).coeff k =
      (cyclic p ξ * ((1+X)^p-1)).coeff k := by
  have e := congrArg (fun f : L[X] => f.coeff k) (equation prim)
  rw [mul_sub,mul_one,coeff_sub,
    show (-X : L[X])^p=C ((-1:L)^p)*X^p by rw [map_pow,map_neg,map_one,←mul_pow,neg_one_mul],
    ←mul_assoc,coeff_mul_X_pow',ite_eq_right (not_le_of_gt kp),sub_zero,
    scale] at e
  rw [mul_sub,mul_one,coeff_sub,sub_mul,one_mul,e]

theorem linear (prim : IsPrimitiveRoot ξ p) :
    (ξ-1)*(cyclic p ξ).coeff 1 = (p:L) := by
  have e := recurrence prim (show 1<p from (Fact.out : p.Prime).one_lt)
  rw [pow_one,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
  simpa [Finset.sum_range_succ,coeff_one_add_X_pow,coeff_one,cyclic_zero] using e

omit [Infinite L] [Fact p.Prime] in
theorem nat_ok (v : AddValuation L (WithTop ℚ)) (k : ℕ) : 0≤v (k:L) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ];exact v.map_le_add ih (by simp)

omit [Infinite L] in
theorem not_close (prim : IsPrimitiveRoot ξ p) (hz : v (ξ-1)=1)
    {k : ℕ} (hn : 0<k) (kp : k<p) : v (ξ^k-1)≤1 := by
  by_contra! h
  have q : (k:ZMod p)=0 := separate prim hz (by
    rw [ZMod.val_natCast_of_lt kp,ZMod.val_zero,pow_zero,div_one]
    exact h)
  have e := ZMod.val_natCast_of_lt kp
  rw [q,ZMod.val_zero] at e
  omega

theorem lower (prim : IsPrimitiveRoot ξ p) (hz : v (ξ-1)=1)
    (vp : v (p:L)=((p-1:ℕ):WithTop ℚ)) {k : ℕ} (hn : 0<k) (kp : k<p) :
    ((p-2:ℕ):WithTop ℚ) ≤ v ((cyclic p ξ).coeff k) := by
  have hp := (Fact.out : p.Prime).two_le
  have z := unit (show 0<v (ξ-1) by rw [hz];exact zero_lt_one)
  have l : v (p:L) ≤ v ((ξ^k-1)*(cyclic p ξ).coeff k) := by
    rw [recurrence prim kp,coeff_mul]
    apply v.map_le_sum
    intro i hi
    have w := Finset.mem_antidiagonal.mp hi
    rw [coeff_sub,coeff_one_add_X_pow]
    by_cases e : i.2=0
    · simp [e]
    obtain ⟨j,eq⟩ := (Fact.out : p.Prime).dvd_choose_self e (show i.2<p by omega)
    rw [coeff_one,ite_eq_right (by omega),sub_zero,eq,Nat.cast_mul,v.map_mul,v.map_mul]
    exact le_add_of_nonneg_of_le (integral p z _) (le_add_of_nonneg_right (nat_ok v _))
  rw [vp,v.map_mul] at l
  have j : ((p-1:ℕ):WithTop ℚ) = 1+((p-2:ℕ):WithTop ℚ) := by norm_cast;omega
  rw [j] at l
  exact (WithTop.add_le_add_iff_left (show (1:WithTop ℚ)≠⊤ by simp)).mp
    (l.trans (add_le_add_left (not_close prim hz hn kp) _))

#print axioms linear
#print axioms lower
end
end Proofs.Beal.VariableSplitFiltrationProduct
