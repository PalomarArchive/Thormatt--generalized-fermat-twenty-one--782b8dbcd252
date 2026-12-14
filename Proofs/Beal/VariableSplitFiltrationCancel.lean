module

public import Proofs.Beal.VariableSplitFiltrationCoordinates
import Mathlib.Tactic

/-! # Cancellation of the deep digit

Use l=m−1 and Y=A/π^p=X^i c U in the residue polynomial model,
where U(0)=1. The cochain is Y_l. The other two terms are given by
the jet of the primitive and the signed exterior expression. The key
identity is logarithmic differentiation of the unit part.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationCancel
open Polynomial VariableSplitFiltrationLog
noncomputable section
set_option maxHeartbeats 1300000

variable {p : ℕ} [Fact p.Prime] {i l : ℕ} {c : ZMod p}
    {P U Y : (ZMod p)[X]}

def euler (P : (ZMod p)[X]) := derivative P * X

theorem euler_coeff (P : (ZMod p)[X]) (k : ℕ) :
    (euler P).coeff k=(k:ZMod p)*P.coeff k := by
  cases k with
  | zero => simp [euler]
  | succ k => rw [euler,coeff_mul_X,coeff_derivative,Nat.cast_succ,mul_comm]

theorem euler_sub (P Q : (ZMod p)[X]) :
    euler (P-Q)=euler P-euler Q := by rw [euler,map_sub,sub_mul];rfl

theorem euler_log (u : U.coeff 0=1) :
    X^p ∣ euler (logarithm U)*U-euler U := by
  have ne : (1-U).coeff 0=0 := by rw [coeff_sub,u];simp
  have w := compose_dvd (B_relation p) ne
  rw [sub_comp,mul_comp,one_comp,sub_comp,one_comp,X_comp,sub_sub_cancel] at w
  rw [euler,euler,logarithm,map_neg,derivative_comp,map_sub,derivative_one,
    zero_sub,neg_mul (derivative U),neg_neg]
  obtain ⟨Z,z⟩ := w
  refine ⟨derivative U * Z,?_⟩
  rw [show X^p=X^(p-1)*X by rw [←pow_succ,Nat.sub_add_cancel (Fact.out : p.Prime).pos]]
  linear_combination derivative U*X*z

theorem euler_monomial (i : ℕ) (c : ZMod p) :
    euler (C c*X^i) = C (i:ZMod p)*(C c*X^i) := by
  ext k
  rw [euler_coeff,coeff_C_mul_X_pow,coeff_C_mul,coeff_C_mul_X_pow]
  split
  · subst k;rfl
  · simp

theorem log_zero (u : U.coeff 0=1) : (logarithm U).coeff 0=0 := by
  rw [logarithm,coeff_neg,coeff_zero_eq_eval_zero,eval_comp,Polynomial.eval_sub,eval_one,
    ←coeff_zero_eq_eval_zero,u,sub_self,←coeff_zero_eq_eval_zero,
    B_coefficient (Fact.out : p.Prime).pos,Nat.cast_zero,inv_zero,neg_zero]

theorem weighted (u : U.coeff 0=1) (y : Y=C c*X^i*U) (h : l<p) :
    (euler (logarithm U)*Y).coeff l=((l:ZMod p)-i)*Y.coeff l := by
  have w : X^p ∣ euler (logarithm U)*Y-euler Y+C (i:ZMod p)*Y := by
    let A := C c*X^i
    have a : euler (A*U) = euler A*U+A*euler U := by
      unfold euler
      rw [derivative_mul]
      ring
    rw [y,a,euler_monomial]
    convert dvd_mul_of_dvd_right (euler_log u) A using 1
    unfold A
    ring
  have t := X_pow_dvd_iff.mp w l h
  rw [coeff_add,coeff_sub,coeff_C_mul,euler_coeff] at t
  linear_combination t

/-- The logarithm with its degree-one (torsion) coordinate removed. -/
def tailLog (P : (ZMod p)[X]) := P-C (P.coeff 1)*X

def row (P Y : (ZMod p)[X]) (l k : ℕ) :=
  ((l:ZMod p)+1-2*k)*P.coeff k*Y.coeff (l-k)

def direct (P Y : (ZMod p)[X]) (l : ℕ) :=
  ∑ k ∈ Finset.Ico 2 l, row P Y l k

theorem expand_row (P Y : (ZMod p)[X]) (l : ℕ) :
    (∑ k ∈ Finset.range (l+1), row P Y l k)=
      ((l:ZMod p)+1)*(P*Y).coeff l-2*(euler P*Y).coeff l := by
  rw [coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [row,euler_coeff]
  ring

theorem direct_eq (hp : P.coeff 0=0) (hy : Y.coeff 0=0) (l : ℕ) :
    direct P Y l = ((l:ZMod p)+1)*(tailLog P*Y).coeff l-
      2*(euler P*Y).coeff l+2*(C (P.coeff 1)*X*Y).coeff l := by
  have e : direct P Y l=∑ k ∈ Finset.range (l+1), row (tailLog P) Y l k := by
    unfold direct
    calc
      _ = ∑ k ∈ Finset.Ico 2 l, row (tailLog P) Y l k := by
        apply Finset.sum_congr rfl
        intro k hk
        have a := Finset.mem_Ico.mp hk
        rw [row,row,tailLog,coeff_sub,coeff_C_mul,coeff_X,ite_eq_right (by omega),mul_zero,sub_zero]
      _ = _ := by
        apply Finset.sum_subset
        · intro k hk
          simp only [Finset.mem_Ico,Finset.mem_range] at *
          omega
        intro k h neq
        rw [Finset.mem_range] at h
        rw [Finset.mem_Ico] at neq
        rcases (by omega : k=0 ∨ k=1 ∨ k=l) with rfl|rfl|rfl
        · simp [row,tailLog,hp]
        · simp [row,tailLog]
        · simp [row,hy]
  rw [e,expand_row,tailLog,euler_sub,
    show euler (C (P.coeff 1)*X)=C (P.coeff 1)*X by rw [euler,derivative_C_mul_X],
    sub_mul (euler P),coeff_sub (euler P*Y)]
  ring

/-- Twice the sum of the signed off-diagonal terms. -/
def alternating (P Y : (ZMod p)[X]) (l : ℕ) :=
  ∑ k ∈ Finset.Ico 2 l, ((l:ZMod p)+1-2*k)*
    (P.coeff k*Y.coeff (l-k)-P.coeff (l+1-k)*Y.coeff (k-1))

theorem double (P Y : (ZMod p)[X]) (l : ℕ) :
    alternating P Y l=2*direct P Y l := by
  have flip (k : ℕ) (hk : k∈Finset.Ico 2 l) : l+1-k∈Finset.Ico 2 l := by
    simp only [Finset.mem_Ico] at *
    omega
  have e : (∑ k∈Finset.Ico 2 l, row P Y l (l+1-k))=direct P Y l := by
    apply Finset.sum_bij (fun i _ => l+1-i) flip
    · intro i hi j hj h
      simp only [Finset.mem_Ico] at *
      omega
    · intro i hi
      exact ⟨l+1-i,flip i hi,by have := Finset.mem_Ico.mp hi;omega⟩
    · exact fun _ _ => rfl
  rw [two_mul,←e]
  conv_rhs => lhs; rw [e,direct]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have q := Finset.mem_Ico.mp hi
  rw [row,row,show l-(l+1-i)=i-1 by omega,Nat.cast_sub (by omega : i≤l+1),Nat.cast_succ]
  ring

/-- Input from the normalized second digit and its lifted boundary.
Both orientations of every interior pair occur in the second equality.
The last two terms encode the torsion and valuation coordinates. -/
structure Inputs (P Y : (ZMod p)[X]) (i l : ℕ) (d F : ZMod p) : Prop where
  primitive : 2*d = -2*Y.coeff l + (tailLog P*Y).coeff l
  exterior : 4*((l:ZMod p)+1)*F=alternating P Y l -
    4*(C (P.coeff 1)*X*Y).coeff l - 4*(p+i:ℕ)*Y.coeff l

theorem cancellation {d F : ZMod p} (hp : 2 < p)
    (u : U.coeff 0=1) (y : Y=C c*X^i*U) (hi : 0 < i) (h : l<p)
    (a : Inputs (logarithm U) Y i l d F) :
    Y.coeff l + ((l:ZMod p)+1)*(d-F)=0 := by
  have ne := cast_ne hp (by decide)
  have w := weighted u y h
  have q : Y.coeff 0=0 := by rw [y,mul_coeff_zero,coeff_C_mul_X_pow,ite_eq_right (by omega),zero_mul]
  have b := a.exterior
  rw [double,direct_eq (log_zero u) q,Nat.cast_add,ZMod.natCast_self,zero_add] at b
  have e : (4:ZMod p) ≠ 0 := by
    have j : (2:ZMod p)≠0 := by simpa using ne
    rw [show (4:ZMod p) = 2*2 by ring]
    exact mul_ne_zero j j
  apply mul_left_cancel₀ e
  rw [mul_zero]
  linear_combination 2*((l:ZMod p)+1)*a.primitive - b + 4*w

/-- Off-diagonal summands indexed once, with k < m−k, m=l+1. -/
def paired (P Y : (ZMod p)[X]) (l : ℕ) :=
  ∑ k ∈ Finset.Ico 2 l, if k < l+1-k then
    ((l:ZMod p)+1-2*k)*(P.coeff k*Y.coeff (l-k)-P.coeff (l+1-k)*Y.coeff (k-1))
      else 0

theorem paired_eq (P Y : (ZMod p)[X]) (l : ℕ) : paired P Y l = direct P Y l := by
  let a := fun k => if k < l+1-k then row P Y l k else 0
  let b := fun k => if l+1-k < k then row P Y l k else 0
  have flip (k : ℕ) (hk : k∈Finset.Ico 2 l) : l+1-k∈Finset.Ico 2 l := by
    simp only [Finset.mem_Ico] at *
    omega
  have e : (∑ k∈Finset.Ico 2 l, b (l+1-k))=∑ k∈Finset.Ico 2 l,b k := by
    apply Finset.sum_bij (fun i _ => l+1-i) flip
    · intro i hi j hj h
      simp only [Finset.mem_Ico] at *
      omega
    · intro i hi
      exact ⟨l+1-i,flip i hi,by have := Finset.mem_Ico.mp hi;omega⟩
    · exact fun _ _ => rfl
  calc
    _ = (∑ k∈Finset.Ico 2 l, a k)+(∑ k∈Finset.Ico 2 l, b (l+1-k)) := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have t := Finset.mem_Ico.mp hk
      unfold a b
      rw [show l+1-(l+1-k)=k by omega]
      by_cases h : k < l+1-k
      · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,row,row,
          Nat.cast_sub (by omega : k≤l+1),Nat.cast_succ,show l-(l+1-k)=k-1 by omega]
        ring
      · simp [h]
    _ = _ := by
      rw [e,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have t := Finset.mem_Ico.mp hk
      unfold a b
      split
      · rw [ite_eq_right (by omega : ¬ l+1-k < k),add_zero]
      split
      · rw [zero_add]
      have eq : l+1=2*k := by omega
      have j := congrArg (fun n : ℕ => (n:ZMod p)) eq
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at j
      simp [row,j]

/-- Twice the corrected base term, leaving the lifted torsion
determinant separate as in VariableSplitSymbolCorrected. -/
def twice_base (P Y : (ZMod p)[X]) (i l : ℕ) :=
  ((l:ZMod p)+1)*(-2*Y.coeff l+(tailLog P*Y).coeff l)
    - paired P Y l + 2*(p+i:ℕ)*Y.coeff l

theorem base_cancel {b : ZMod p} (hp : 2 < p)
    (u : U.coeff 0=1) (y : Y=C c*X^i*U) (hi : 0 < i) (hl : 0<l) (h : l<p)
    (base : 2*b=twice_base (logarithm U) Y i l) :
    Y.coeff l + b + (logarithm U).coeff 1 * Y.coeff (l-1)=0 := by
  have ne : (2:ZMod p)≠0 := by simpa using cast_ne hp (by decide)
  have w := weighted u y h
  have q : Y.coeff 0=0 := by rw [y,mul_coeff_zero,coeff_C_mul_X_pow,ite_eq_right (by omega),zero_mul]
  have t : (C ((logarithm U).coeff 1)*X*Y).coeff l =
      (logarithm U).coeff 1 * Y.coeff (l-1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
    rw [mul_assoc,mul_comm X,coeff_C_mul,coeff_mul_X,Nat.succ_sub_one]
  rw [twice_base,paired_eq,direct_eq (log_zero u) q,Nat.cast_add,ZMod.natCast_self,zero_add,t] at base
  apply mul_left_cancel₀ ne
  rw [mul_zero]
  linear_combination base + 2*w

#print axioms cancellation
#print axioms base_cancel
end
end Proofs.Beal.VariableSplitFiltrationCancel
