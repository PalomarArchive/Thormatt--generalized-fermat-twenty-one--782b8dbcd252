module

public import Proofs.Beal.QuarticFactorLabels
import all Proofs.Beal.QuarticFactorLabels
import all Proofs.Beal.QuarticPeriodPolynomial
import Mathlib.Tactic

/-! # Smoothed Stickelberger polynomials at the exceptional conductors -/

@[expose] public section
namespace Proofs.Beal.ExceptionalStickelberger
open Polynomial
open QuarticFactorLabels (unpack map_unpack)
open QuarticPeriodPolynomial (eval_determines)
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

/-- The unit congruent to 5^i modulo p and 2^k modulo 5. -/
def representative (p i k : ℕ) : ℕ :=
  let r := 5^i % p
  r + p * (((p : ZMod 5)⁻¹.val * (2^k + 5 - r%5)) % 5)

abbrev Coordinates (p : ℕ) := Fin (p-1) × Fin 4
abbrev UnitResidue (p : ℕ) := {b : Fin (5*p) // b.val.Coprime (5*p)}

def logP (p table b : ℕ) := table / 2^(10*(b%p)) % 1024

def logFive (b : ℕ) := match b%5 with
  | 2 => 1
  | 4 => 2
  | 3 => 3
  | _ => 0

/-- The packed inverse logarithms certify both directions of the actual CRT
    enumeration, including the least nonnegative representative and both residues. -/
def Enumeration (p table : ℕ) : Prop :=
  (∀ q : Coordinates p, let r := representative p q.1 q.2
    r < 5*p ∧ r.Coprime (5*p) ∧ r%p = 5^(q.1.val)%p ∧ r%5 = 2^(q.2.val)%5 ∧
      logP p table r = q.1.val ∧ logFive r = q.2.val) ∧
  (∀ b : Fin (5*p), b.val.Coprime (5*p) →
    logP p table b.val < p-1 ∧ logFive b.val < 4 ∧
      representative p (logP p table b.val) (logFive b.val) = b.val)

instance (p table : ℕ) : Decidable (Enumeration p table) :=
  inferInstanceAs (Decidable (_ ∧ _))

def residueEquiv (p table : ℕ) (h : Enumeration p table) : Coordinates p ≃ UnitResidue p where
  toFun q := ⟨⟨_,(h.1 q).1⟩,(h.1 q).2.1⟩
  invFun b := (⟨_,(h.2 b.1 b.2).1⟩,⟨_,(h.2 b.1 b.2).2.1⟩)
  left_inv q := Prod.ext (Fin.ext (h.1 q).2.2.2.2.1) (Fin.ext (h.1 q).2.2.2.2.2)
  right_inv b := Subtype.ext (Fin.ext (h.2 b.1 b.2).2.2)

/-- Coefficient at the inverse of the enumerated automorphism, with smoothing p+1. -/
def weight (p i k : ℕ) := (p+1)*representative p i k / (5*p)

def row (p s i : ℕ) := weight p i 0 + s*weight p i 1 + s^2*weight p i 2 + s^3*weight p i 3

def folded (p s i : ℕ) := (row p s i + 4*row p s (i+(p-1)/2)) % 5

/-- The first `n` coefficients starting at index `i`, in ascending powers of `x`. -/
def series {R : Type*} [Semiring R] (x : R) (f : ℕ → ℕ) : ℕ → ℕ → R
  | 0, _ => 0
  | n+1, i => (f i : R) + x * series x f n (i+1)

def block {R : Type*} [Semiring R] (p s : ℕ) (x : R) :=
  series x (folded p s) ((p-1)/2) 0

private theorem map_series {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (x : R) (f : ℕ → ℕ) (n i : ℕ) : φ (series x f n i) = series (φ x) f n i := by
  induction n generalizing i with
  | zero => simp [series]
  | succ n ih => simp [series,ih]

private theorem series_eq_sum {R : Type*} [Semiring R] (x : R) (f : ℕ → ℕ) (n i : ℕ) :
    series x f n i = ∑ k ∈ Finset.range n, x^k * (f (i+k) : R) := by
  induction n generalizing i with
  | zero => simp [series]
  | succ n ih =>
    rw [series,ih,Finset.mul_sum,Finset.sum_range_succ']
    simp only [pow_zero,one_mul,Nat.add_zero,pow_succ',mul_assoc]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [show i + 1 + k = i + (k+1) by omega]

theorem block_eq_sum {R : Type*} [Semiring R] (p s : ℕ) (x : R) :
    block p s x = ∑ i ∈ Finset.range ((p-1)/2), x^i * (folded p s i : R) := by
  simpa only [block,Nat.zero_add] using series_eq_sum x (folded p s) ((p-1)/2) 0

private theorem map_block {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (p s : ℕ) (x : R) : φ (block p s x) = block p s (φ x) := map_series ..

structure Certificate where
  inverse : ℕ
  high : ℕ
  carry : ℕ

def base := 2^32

def lhs {R : Type*} [Semiring R] (p s : ℕ) (c : Certificate) (x : R) :=
  let n := (p-1)/2
  unpack 8 x n c.inverse * block p s x + series x (fun _ => 1) n 0 * (n:R) * 25

def rhs {R : Type*} [Semiring R] (p : ℕ) (c : Certificate) (x : R) :=
  let n := (p-1)/2
  1 + unpack 65536 x n c.high*(1+x^n) + unpack 65536 x n c.carry*5

def Valid (p s : ℕ) (c : Certificate) : Prop :=
  lhs p s c (1:ℕ) < base ∧ rhs p c (1:ℕ) < base ∧ lhs p s c base = rhs p c base

instance (p s : ℕ) (c : Certificate) : Decidable (Valid p s c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem map_l {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (p s : ℕ) (c : Certificate) (x : R) : φ (lhs p s c x) = lhs p s c (φ x) := by
  simp only [lhs,map_add,map_mul,map_block,map_unpack,map_series,map_ofNat,map_natCast]

private theorem map_r {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (p : ℕ) (c : Certificate) (x : R) : φ (rhs p c x) = rhs p c (φ x) := by
  simp only [rhs,map_add,map_mul,map_unpack,map_pow,map_one,map_ofNat]

private theorem polynomial_identity (p s : ℕ) (c : Certificate) (h : Valid p s c) :
    lhs p s c (X : ℕ[X]) = rhs p c X := by
  have l (x : ℕ) : (lhs p s c (X : ℕ[X])).eval x = lhs p s c x := by
    simpa only [coe_evalRingHom,eval_X] using map_l (evalRingHom x) p s c X
  have r (x : ℕ) : (rhs p c (X : ℕ[X])).eval x = rhs p c x := by
    simpa only [coe_evalRingHom,eval_X] using map_r (evalRingHom x) p c X
  exact eval_determines (l 1 ▸ h.1) (r 1 ▸ h.2.1) ((l base).trans (h.2.2.trans (r base).symm))

theorem coprime (p s : ℕ) (c : Certificate) (h : Valid p s c) :
    IsCoprime (block p s (X : (ZMod 5)[X])) (X^((p-1)/2)+1) := by
  have eq := polynomial_identity p s c h
  let φ := eval₂RingHom (Nat.castRingHom ((ZMod 5)[X])) X
  have ident := congrArg φ eq
  rw [map_l,map_r,show φ X=X from eval₂_X ..] at ident
  have five : (5 : (ZMod 5)[X])=0 := CharP.cast_eq_zero _ 5
  have big : (25 : (ZMod 5)[X])=0 := by rw [show (25:(ZMod 5)[X])=5*5 by norm_num, five,zero_mul]
  simp only [lhs,rhs,big,five,mul_zero,add_zero] at ident
  refine ⟨unpack 8 X ((p-1)/2) c.inverse,-unpack 65536 X ((p-1)/2) c.high,?_⟩
  linear_combination ident

/-- Evaluation on an actual element of an abelian group. Only this element must
    be killed by five. The remainder identity holds on arbitrary endomorphisms. -/
theorem kernel_trivial {A : Type*} [AddCommGroup A] (p s : ℕ)
    (c : Certificate) (ok : Valid p s c) (T : Module.End ℤ A) (a : A)
    (five : 5 • a = 0) (negative : (T^((p-1)/2)) a = -a)
    (killed : block p s T a = 0) : a=0 := by
  let φ := (aeval T : ℕ[X] →ₐ[ℕ] Module.End ℤ A).toRingHom
  have eq := congrArg φ (polynomial_identity p s c ok)
  rw [map_l,map_r,show φ X=T from aeval_X T] at eq
  have h := congrArg (fun V : Module.End ℤ A => V a) eq
  have more : 25 • a=0 := by
    rw [show 25=5*5 by decide,mul_smul,five,smul_zero]
  simpa only [lhs,rhs,LinearMap.add_apply,mul_apply_eq_comp,Module.End.ofNat_apply,
    one_apply_eq_self,killed,negative,five,more,add_neg_cancel,map_zero,zero_add,add_zero] using h.symm

section Action
variable {A : Type*} [AddCommGroup A]

/-- The action using the original four weights at each residue modulo `p`.
    The two operators correspond to the inverse CRT generators. -/
def weighted (p : ℕ) (T U : Module.End ℤ A) (a : A) (i : ℕ) :=
  (T^i) (weight p i 0 • a + weight p i 1 • U a +
    weight p i 2 • (U^2) a + weight p i 3 • (U^3) a)

def smoothedAction (p : ℕ) (T U : Module.End ℤ A) (a : A) :=
  ∑ i ∈ Finset.range (2*((p-1)/2)), weighted p T U a i

/-- The sum over every unit residue, indexed by its least nonnegative integer
    representative. With inverse generators `T,U` this is the positive smoothing sum. -/
def unitAction (p table : ℕ) (T U : Module.End ℤ A) (a : A) :=
  ∑ b : UnitResidue p, ((p+1)*b.1.val/(5*p)) •
    (T^(logP p table b.1.val)) ((U^(logFive b.1.val)) a)

theorem unitAction_eq (p table : ℕ) (h : Enumeration p table) (n : 2*((p-1)/2)=p-1)
    (T U : Module.End ℤ A) (a : A) : unitAction p table T U a = smoothedAction p T U a := by
  let e := residueEquiv p table h
  let action (b : UnitResidue p) := ((p+1)*b.1.val/(5*p)) •
    (T^(logP p table b.1.val)) ((U^(logFive b.1.val)) a)
  have entry (q : Coordinates p) : action (e q) = weight p q.1 q.2 • (T^q.1.val) ((U^q.2.val) a) := by
    change ((p+1)*representative p q.1 q.2/(5*p)) •
      (T^logP p table (representative p q.1 q.2)) ((U^logFive (representative p q.1 q.2)) a) = _
    rw [(h.1 q).2.2.2.2.1,(h.1 q).2.2.2.2.2]
    rfl
  change ∑ b, action b = _
  rw [← Equiv.sum_comp e action]
  simp only [entry,Fintype.sum_prod_type]
  rw [smoothedAction,n,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [Fin.sum_univ_four,weighted,map_nsmul]

private theorem reduce_five (a : A) (h : 5 • a = 0) (m : ℕ) :
    (m%5) • a = m • a := by
  conv_rhs => rw [← Nat.mod_add_div m 5, add_smul, mul_comm 5 _, mul_smul, h,
    smul_zero, add_zero]

private theorem four_smul (a : A) (h : 5 • a = 0) : 4 • a = -a := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [show 5=4+1 by decide,add_smul,one_smul] using h

private theorem folded_smul (p s i : ℕ) (a : A) (h : 5 • a = 0) :
    folded p s i • a = row p s i • a - row p s (i+(p-1)/2) • a := by
  rw [folded,reduce_five a h,add_smul,mul_comm 4 _,mul_smul,four_smul a h,smul_neg,sub_eq_add_neg]

private theorem weighted_eigen (p s i : ℕ) (T U : Module.End ℤ A) (a : A)
    (eigen : U a = s • a) : weighted p T U a i = (T^i) (row p s i • a) := by
  have powers (k : ℕ) : (U^k) a = s^k • a := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_apply_eq_comp,ih,map_nsmul,eigen,pow_succ,mul_smul]
  simp only [weighted,eigen,powers,row,add_smul,mul_smul]
  congr 1
  simp only [smul_smul,Nat.mul_comm]

/-- On an eigenvector for the mod-five generator the original smoothed sum
    becomes the folded polynomial evaluated at the other generator. -/
theorem action_on_eigen (p s : ℕ) (T U : Module.End ℤ A) (a : A)
    (h : 5 • a = 0) (negative : (T^((p-1)/2)) a = -a) (eigen : U a = s • a) :
    smoothedAction p T U a = block p s T a := by
  let n := (p-1)/2
  rw [smoothedAction,two_mul,Finset.sum_range_add,← Finset.sum_add_distrib,
    block_eq_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [weighted_eigen p s _ T U a eigen,weighted_eigen p s _ T U a eigen,
    mul_apply_eq_comp,natCast_apply_eq_smul,folded_smul p s i a h,map_sub,
    show (p-1)/2+i = i+n by dsimp [n]; omega,pow_add,mul_apply_eq_comp]
  simp only [n,map_nsmul,negative,smul_neg,map_neg,sub_eq_add_neg]

/-- Vanishing on the whole simultaneous component. The annihilator is the
    original sum with positive integer coefficients before any sign projection. -/
theorem simultaneous_trivial (p : ℕ) (plus minus : Certificate)
    (hp : Valid p 1 plus) (hm : Valid p 4 minus) (T U : Module.End ℤ A)
    (comm : Commute T U) (ann : ∀ x, smoothedAction p T U x = 0)
    (a : A) (five : 5 • a = 0) (negative : (T^((p-1)/2)) a = -a)
    (fixed : (U^2) a = a) : a = 0 := by
  have u5 : 5 • U a = 0 := by rw [← map_nsmul,five,map_zero]
  have u2 : U (U a) = a := by simpa only [pow_two,mul_apply_eq_comp] using fixed
  have tu : (T^((p-1)/2)) (U a) = - U a := by
    have e := congrArg (fun V : Module.End ℤ A => V a) (comm.pow_left ((p-1)/2)).eq
    simpa only [mul_apply_eq_comp,negative,map_neg] using e
  have kill (s : ℕ) (c : Certificate) (ok : Valid p s c) (b : A) (h5 : 5 • b = 0)
      (neg : (T^((p-1)/2)) b = -b) (eig : U b = s • b) : b=0 :=
    kernel_trivial p s c ok T b h5 neg ((action_on_eigen p s T U b h5 neg eig).symm.trans (ann b))
  have pos := kill 1 plus hp (a + U a) (by simp [smul_add,five,u5])
    (by simp [map_add,negative,tu,neg_add_rev,add_comm])
    (by simp [map_add,u2,add_comm])
  have sub5 : 5 • (a - U a) = 0 := by simp [smul_sub,five,u5]
  have neg := kill 4 minus hm (a - U a) sub5 (by rw [map_sub,negative,tu]; abel)
    (by rw [map_sub,u2,four_smul _ sub5]; abel)
  have aa : a+a=0 := by rw [← sub_eq_zero.mp neg] at pos; exact pos
  have twice : 2 • a=0 := by simpa only [two_smul] using aa
  simpa only [show 5=2*2+1 by decide,add_smul,mul_smul,twice,smul_zero,one_smul,zero_add] using five

end Action

end Proofs.Beal.ExceptionalStickelberger
