module

public import Proofs.Beal.VariableSplitFiltrationEstimate
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-! # The transfer polynomial below degree p

Evaluate the ordinary truncated exponential E at x = c·t^i. Its p-th
power has coefficient p^k / k! in degree k below p, by the differential
equation. Keeping all k<p works uniformly for every positive i.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationTransfer
open Polynomial VariableSplitFiltrationProduct
noncomputable section
set_option maxHeartbeats 1100000

variable {L : Type*} [Field L] {p : ℕ} {x : L} {v : AddValuation L (WithTop ℚ)}

def E (L : Type*) [Field L] (p : ℕ) : L[X] :=
  ∑ k ∈ Finset.range p, C ((k.factorial : L)⁻¹) * X^k

theorem coefficient (k : ℕ) (h : k<p) :
    (E L p).coeff k=(k.factorial:L)⁻¹ := by
  simp [E,h]

theorem int_ok (v : AddValuation L (WithTop ℚ)) (k : ℤ) : 0≤v (k:L) := by
  cases k with
  | ofNat n => simpa using nat_ok v n
  | negSucc n =>
    rw [show ((Int.negSucc n):L) = -((n+1:ℕ):L) by norm_cast,v.map_neg]
    exact nat_ok v _

theorem unit_of_coprime (hp : 0<v (p:L)) {k : ℕ} (h : p.Coprime k) : v (k:L)=0 := by
  obtain ⟨a,b,e⟩ := h.isCoprime
  have eq := congrArg (Int.castRingHom L) e
  rw [map_add,map_mul,map_mul,map_natCast,map_natCast,map_one] at eq
  have q : 0<v ((a:L)*p) := by
    rw [v.map_mul]
    exact hp.trans_le (le_add_of_nonneg_left (int_ok v a))
  apply le_antisymm _ (nat_ok v k)
  by_contra! w
  have z : 0<v ((b:L)*k) := by
    rw [v.map_mul]
    exact w.trans_le (le_add_of_nonneg_left (int_ok v b))
  have t := v.map_lt_add q z
  rw [show (a:L)*p+(b:L)*k=1 from eq,v.map_one] at t
  exact lt_irrefl _ t

variable [Fact p.Prime]

theorem fact_unit (hp : 0<v (p:L)) {k : ℕ} (h : k<p) : v (k.factorial:L)=0 :=
  unit_of_coprime hp ((Fact.out : p.Prime).coprime_factorial_of_lt h)

theorem denominator (hp : 0<v (p:L)) {k : ℕ} (h : k<p) : (k.factorial:L)≠0 :=
  VariableSplitFiltrationInertia.unit_ne (fact_unit hp h)

theorem coefficient_zero (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] :
    (E L p).coeff 0=1 := by simp [coefficient 0 (Fact.out : p.Prime).pos]

theorem differential (hp : 0<v (p:L)) {k : ℕ} (h : k+1<p) :
    (derivative (E L p)).coeff k=(E L p).coeff k := by
  rw [coeff_derivative,coefficient _ h,coefficient _ (by omega : k<p)]
  have a := denominator hp h
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at a ⊢
  have e := (mul_ne_zero_iff.mp a).1
  have j := (mul_ne_zero_iff.mp a).2
  field_simp

theorem recurrence (hp : 0<v (p:L)) {k : ℕ} (h : k+1<p) :
    ((E L p)^p).coeff (k+1)*((k:L)+1)=(p:L)*((E L p)^p).coeff k := by
  let f := C (p:L)*(E L p)^(p-1)
  have eq : (f*derivative (E L p)).coeff k=(f*E L p).coeff k := by
    rw [coeff_mul,coeff_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have t := Finset.mem_antidiagonal.mp hi
    rw [differential hp (by omega : i.2+1<p)]
  rw [←coeff_derivative,derivative_pow,eq]
  unfold f
  rw [mul_assoc,←pow_succ,Nat.sub_add_cancel (Fact.out : p.Prime).pos,coeff_C_mul]

theorem low (hp : 0<v (p:L)) {k : ℕ} (h : k<p) :
    ((E L p)^p).coeff k=(p:L)^k/(k.factorial:L) := by
  induction k with
  | zero =>
    rw [coeff_zero_eq_eval_zero,eval_pow,←coeff_zero_eq_eval_zero,coefficient_zero]
    simp
  | succ k ih =>
    have eq := recurrence hp h
    rw [ih (by omega)] at eq
    have a := denominator hp h
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at a ⊢
    rw [pow_succ']
    have b := (mul_ne_zero_iff.mp a).2
    apply (eq_div_iff a).mpr
    rw [←mul_assoc,eq,mul_assoc,div_mul_cancel₀ _ b]

def difference (L : Type*) [Field L] (p : ℕ) : L[X] :=
  (E L p)^p-expand L p (E L p)-C (p:L)*X

theorem low_bound (vp : v (p:L)=((p-1:ℕ):WithTop ℚ)) {k : ℕ} (h : k<p) :
    (p:WithTop ℚ) ≤ v ((difference L p).coeff k) := by
  have hp := (Fact.out : p.Prime).two_le
  have vp0 : 0 < v (p:L) := by rw [vp];norm_cast;omega
  unfold difference
  rw [coeff_sub,coeff_sub,low vp0 h,coeff_expand (Fact.out : p.Prime).pos,coeff_C_mul,coeff_X]
  by_cases e : k=0
  · simp [e,coefficient_zero]
  have t : ¬p∣k := fun d => h.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero e) d)
  rw [ite_eq_right t,sub_zero]
  by_cases j : 1=k
  · simp [←j]
  rw [ite_eq_right j,mul_zero,sub_zero,div_eq_mul_inv,v.map_mul,v.map_inv,fact_unit vp0 h,
    neg_zero,add_zero,v.map_pow,vp]
  have a : p ≤ k*(p-1) := by
    have b := Nat.mul_le_mul_right (p-1) (by omega : 2≤k)
    omega
  have b : ((k*(p-1):ℕ):WithTop ℚ) = k • ((p-1:ℕ):WithTop ℚ) := by
    rw [←WithTop.coe_natCast,←WithTop.coe_natCast,←WithTop.coe_nsmul]
    congr 1
    rw [nsmul_eq_mul,Nat.cast_mul]
  rw [←b]
  exact_mod_cast a

theorem eval_sub (x : L) :
    (E L p).eval x - 1 = ∑ i ∈ Finset.range (p-1), ((i+1).factorial:L)⁻¹ * x^(i+1) := by
  unfold E
  rw [eval_finsetSum]
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  have e := Finset.sum_range_succ' (fun i => ((i.factorial:L)⁻¹)*x^i) (p-1)
  rw [Nat.sub_add_cancel (Fact.out : p.Prime).pos] at e
  rw [e]
  simp

theorem eval_integral (hp : 0<v (p:L)) (x1 : 1≤v x) :
    1≤v ((E L p).eval x-1) := by
  rw [eval_sub]
  apply v.map_le_sum
  intro i hi
  have t := Finset.mem_range.mp hi
  rw [v.map_mul,v.map_inv,fact_unit hp (by omega : i+1<p),neg_zero,zero_add,pow_succ,
    v.map_mul,v.map_pow]
  exact le_add_of_nonneg_of_le (nsmul_nonneg (zero_le_one.trans x1) _) x1

theorem eval_move {Γ : Type*} [Group Γ] [MulSemiringAction Γ L] {g : Γ}
    (hp : 0<v (p:L)) (h : 0<v x) (gx : 1≤v ((g • x)/x-1)) (xn : x≠0) :
    VariableSplitFiltrationInertia.Close v ((g • (E L p).eval x)/(E L p).eval x) := by
  have e := (sub_eq_iff_eq_add'.mp (eval_sub (p:=p) x))
  rw [e]
  apply VariableSplitFiltrationDeep.poly_move x h gx xn _ _ (fun i => i+1)
  · intro i hi
    have t := Finset.mem_range.mp hi
    rw [v.map_inv,fact_unit hp (by omega : i+1<p),neg_zero]
  · intro i _
    let φ := MulSemiringAction.toRingHom Γ L g
    change φ (((i+1).factorial:L)⁻¹) = _
    rw [map_inv₀,map_natCast]
  · intro i _
    omega

#print axioms low
#print axioms low_bound
#print axioms eval_move
end
end Proofs.Beal.VariableSplitFiltrationTransfer
