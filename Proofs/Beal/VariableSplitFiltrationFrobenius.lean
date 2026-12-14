module

public import Proofs.Beal.VariableSplitFiltrationTransfer
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # Transfer through the entire deep band

Clear the factorial denominators and use Frobenius over the prime field
for the high coefficients. Together with the low recurrence this gives
the required estimate on E(x)^p/E(x^p) for v(x)>0 and v(x^p)≥1.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationFrobenius
open Polynomial VariableSplitFiltrationInertia VariableSplitFiltrationDeep
  VariableSplitFiltrationEstimate VariableSplitFiltrationTransfer
noncomputable section
set_option maxHeartbeats 1400000

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]
  {x π ξ t c s α β γ V : L} {v : AddValuation L (WithTop ℚ)}

def denom (p : ℕ) := (p-1).factorial

def H (p : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range p, C ((denom p / i.factorial:ℕ):ℤ) * X^i

def error (p : ℕ) : ℤ[X] :=
  H p^p - C ((denom p:ℤ)^(p-1))*expand ℤ p (H p)
    - C ((denom p:ℤ)^p*p)*X

theorem prime_den (p : ℕ) [Fact p.Prime] : (denom p:ZMod p)≠0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  intro d
  have co : p.Coprime (denom p) := (Fact.out : p.Prime).coprime_factorial_of_lt
    (Nat.sub_lt (Fact.out : p.Prime).pos (by decide : 0<1))
  rw [Nat.Coprime,Nat.gcd_eq_left d] at co
  exact (Fact.out : p.Prime).ne_one co

theorem error_dvd (p : ℕ) [Fact p.Prime] (k : ℕ) : (p:ℤ)∣(error p).coeff k := by
  have h : (error p).map (Int.castRingHom (ZMod p))=0 := by
    rw [error,Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,
      Polynomial.map_mul,map_C,map_C,map_expand,map_X,ZMod.expand_card]
    simp [ZMod.pow_card_sub_one_eq_one (prime_den p)]
  have e := congrArg (fun f : (ZMod p)[X] => f.coeff k) h
  simpa [coeff_map,ZMod.intCast_zmod_eq_zero_iff_dvd] using e

theorem clear (hp : 0<v (p:L)) :
    (H p).map (Int.castRingHom L)=C (denom p:L)*E L p := by
  unfold H E
  rw [Polynomial.map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have ip := Finset.mem_range.mp hi
  have d : i.factorial ∣ denom p := Nat.factorial_dvd_factorial (by omega)
  rw [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,←mul_assoc,←map_mul,map_natCast]
  have eq : ((denom p/i.factorial:ℕ):L)=(denom p:L)*(i.factorial:L)⁻¹ := by
    rw [←div_eq_mul_inv,eq_div_iff (denominator hp ip),←Nat.cast_mul,Nat.div_mul_cancel d]
  rw [eq]

theorem scaled (hp : 0<v (p:L)) :
    (error p).map (Int.castRingHom L)=C ((denom p:L)^p)*difference L p := by
  rw [error,Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,
    Polynomial.map_mul,map_C,map_C,map_expand,map_X,map_pow (Int.castRingHom L),map_natCast (Int.castRingHom L),
    map_mul (Int.castRingHom L),map_pow (Int.castRingHom L),map_natCast (Int.castRingHom L),
    map_natCast (Int.castRingHom L),clear hp,mul_pow,map_mul,expand_C,
    difference,mul_sub,mul_sub,←mul_assoc,←map_mul,
    ←pow_succ,Nat.sub_add_cancel (Fact.out : p.Prime).pos,←map_pow,
    ←mul_assoc,←map_mul]

theorem high_bound (vp : v (p:L)=((p-1:ℕ):WithTop ℚ)) (k : ℕ) :
    ((p-1:ℕ):WithTop ℚ)≤v ((difference L p).coeff k) := by
  have hp := (Fact.out : p.Prime).two_le
  have t : 0<v (p:L) := by rw [vp];norm_cast;omega
  have e := congrArg (fun f : L[X] => f.coeff k) (scaled t)
  rw [coeff_map,coeff_C_mul] at e
  obtain ⟨z,h⟩ := error_dvd p k
  rw [h,map_mul,map_natCast] at e
  have g := congrArg v e
  rw [v.map_mul,v.map_mul,v.map_pow,show v (denom p:L)=0 from
    fact_unit t (by omega : p-1<p),smul_zero,zero_add,vp] at g
  rw [←g]
  exact le_add_of_nonneg_right (int_ok v z)

theorem transfer (vp : v (p:L)=((p-1:ℕ):WithTop ℚ)) (h : 0<v x) (hx : 1≤v (x^p)) :
    (p:WithTop ℚ)≤v (((E L p).eval x)^p-(E L p).eval (x^p)-(p:L)*x) := by
  have hp := (Fact.out : p.Prime).two_le
  have e : (difference L p).eval x=((E L p).eval x)^p-(E L p).eval (x^p)-(p:L)*x := by
    rw [difference,Polynomial.eval_sub,Polynomial.eval_sub,eval_pow,expand_eval,eval_mul,eval_C,eval_X]
  rw [←e,eval_eq_sum_range]
  apply v.map_le_sum
  intro i _
  rw [v.map_mul]
  by_cases lt : i<p
  · exact le_add_of_le_of_nonneg (low_bound vp lt) (by rw [v.map_pow];exact nsmul_nonneg h.le _)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
  rw [pow_add,v.map_mul]
  have a : 0≤v (x^k) := by rw [v.map_pow];exact nsmul_nonneg h.le _
  have e : (p:WithTop ℚ)=((p-1:ℕ):WithTop ℚ)+1 := by norm_cast;omega
  rw [e]
  exact add_le_add (high_bound vp _) (le_add_of_le_of_nonneg hx a)

theorem transfer_ratio (vp : v (p:L)=((p-1:ℕ):WithTop ℚ)) (h : 0<v x) (hx : 1≤v (x^p)) :
    (p:WithTop ℚ)≤v (((E L p).eval x)^p/(E L p).eval (x^p)-(1+(p:L)*x)) := by
  have hp := (Fact.out : p.Prime).two_le
  have vp0 : 0<v (p:L) := by rw [vp];norm_cast;omega
  have t := eval_integral vp0 hx
  have z := unit (zero_lt_one.trans_le t)
  have w := transfer vp h hx
  let D := (E L p).eval (x^p)
  let B := ((E L p).eval x)^p
  have nz : D≠0 := unit_ne z
  rw [show B/D-(1+(p:L)*x)=(B-D-(p:L)*x- (p:L)*x*(D-1))/D by
    apply (eq_div_iff nz).mpr;rw [sub_mul,div_mul_cancel₀ _ nz];ring,
    div_eq_mul_inv,v.map_mul,v.map_inv,show v D=0 from z,neg_zero,add_zero]
  apply v.map_le_sub w
  rw [v.map_mul,v.map_mul,vp]
  exact le_trans (show (p:WithTop ℚ)≤((p-1:ℕ):WithTop ℚ)+1 by norm_cast;omega)
    (add_le_add (le_add_of_nonneg_right h.le) t)

theorem second (hπ : v π=1) (ram : π^(p-1)= -(p:L))
    (h : 0<v x) (hx : 1≤v (x^p)) (hs : 1≤v (s-1)) :
    (p:WithTop ℚ)≤v (((E L p).eval x)^p/(E L p).eval (x^p) - (1-π^(p-2)*(π*s*x))) := by
  have hp := (Fact.out : p.Prime).two_le
  have vp := prime_value hπ ram
  have eq : π^(p-2)*π= -(p:L) := by rw [←pow_succ,show p-2+1=p-1 by omega,ram]
  have w := transfer_ratio vp h hx
  let B := ((E L p).eval x)^p/(E L p).eval (x^p)
  rw [show B-(1-π^(p-2)*(π*s*x)) = B-(1+(p:L)*x) - (p:L)*x*(s-1) by
    linear_combination s*x*eq]
  apply v.map_le_sub w
  rw [v.map_mul,v.map_mul,vp]
  exact le_trans (show (p:WithTop ℚ)≤((p-1:ℕ):WithTop ℚ)+1 by norm_cast;omega)
    (add_le_add (le_add_of_nonneg_right h.le) hs)

/-- The sole term which may survive at exact valuation p is a function
of the ground-field argument y=x^p. -/
def carry (p : ℕ) (y : L) := (difference L p).coeff p * y

theorem carry_bound (vp : v (p:L)=((p-1:ℕ):WithTop ℚ)) (hx : 1≤v x) :
    (p:WithTop ℚ) ≤ v (carry p x) := by
  have hp := (Fact.out : p.Prime).two_le
  rw [carry,v.map_mul]
  exact le_trans (show (p:WithTop ℚ)≤((p-1:ℕ):WithTop ℚ)+1 by norm_cast;omega)
    (add_le_add (high_bound vp _) hx)

theorem strict_transfer (vp : v (p:L)=((p-1:ℕ):WithTop ℚ)) (h : 0<v x) (hx : 1≤v (x^p)) :
    (p:WithTop ℚ)<v (((E L p).eval x)^p-(E L p).eval (x^p)-(p:L)*x-carry p (x^p)) := by
  have hp := (Fact.out : p.Prime).two_le
  let R := difference L p
  let B := R-C (R.coeff p)*X^p
  have ev : B.eval x=((E L p).eval x)^p-(E L p).eval (x^p)-(p:L)*x-carry p (x^p) := by
    unfold B R carry difference
    rw [Polynomial.eval_sub,Polynomial.eval_sub,Polynomial.eval_sub,eval_pow,expand_eval,
      eval_mul,eval_C,eval_X,eval_mul,eval_C,eval_pow,eval_X]
  rw [←ev,eval_eq_sum_range]
  apply v.map_lt_sum (by simp)
  intro i _
  unfold B
  rw [coeff_sub,coeff_C_mul_X_pow]
  by_cases eq : i=p
  · rw [ite_eq_left eq,eq]
    simp
  rw [ite_eq_right eq,sub_zero,v.map_mul]
  by_cases z : i=0
  · have r : R.coeff 0=0 := by
      unfold R difference
      rw [coeff_zero_eq_eval_zero]
      simp [expand_eval,zero_pow (NeZero.ne p),←coeff_zero_eq_eval_zero,coefficient_zero]
    simp [z,r]
  by_cases lt : i<p
  · have m : 0<v (x^i) := by rw [v.map_pow];exact nsmul_pos h z
    have a : (p:WithTop ℚ)<(p:WithTop ℚ)+v (x^i) := by
      simpa using WithTop.add_lt_add_left (show (p:WithTop ℚ)≠⊤ by simp) m
    exact a.trans_le (add_le_add_left (low_bound vp lt) _)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
  have a : 0<v (x^k) := by rw [v.map_pow];exact nsmul_pos h (by omega)
  have b : (p:WithTop ℚ)≤v (R.coeff (p+k))+v (x^p) :=
    le_trans (show (p:WithTop ℚ)≤((p-1:ℕ):WithTop ℚ)+1 by norm_cast;omega)
      (add_le_add (high_bound vp _) hx)
  rw [pow_add,v.map_mul,←add_assoc]
  exact lt_of_lt_of_le (show (p:WithTop ℚ)<(p:WithTop ℚ)+v (x^k) by
    simpa using WithTop.add_lt_add_left (show (p:WithTop ℚ)≠⊤ by simp) a)
    (add_le_add_left b _)

#print axioms high_bound
#print axioms second
#print axioms strict_transfer
end
end Proofs.Beal.VariableSplitFiltrationFrobenius
