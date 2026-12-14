module

public import Proofs.Beal.VariableR203Parity
import Mathlib.Tactic

/-! # A polynomial for the primitive odd product at conductor 203

The 84 odd factors are cleared at their primitive conductors. At the
character root we can multiply by (1-X^12)(1-X^28)(1-X^42), which
kills all the nonprimitive components of the cyclic product. Compare
the two resulting sums of nonnegative terms by Kronecker substitution
modulo B^84-1. A mass bound rules out both carries and wraparound.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203Bernoulli
open Finset DirichletCharacter VariableR203Parity Polynomial
open VariableR203Zeta (Character)
open SeventeenParityValues (firstBernoulli)
open scoped ComplexConjugate
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1200

abbrev Index := Fin 84

def pair (i : Index) : Parameter :=
  (⟨i.val / 14, by omega⟩, ⟨2*(i.val%14)+1-((i.val/14)%2), by omega⟩)

private theorem pair_odd (i : Index) : ((pair i).1.val+(pair i).2.val)%2=1 := by
  exact (show ∀ i : Index, ((pair i).1.val+(pair i).2.val)%2=1 by decide +kernel) i

private theorem pair_injective : Function.Injective pair := by unfold Function.Injective; decide +kernel

private theorem pair_surjective (p : Parameter) (h : (p.1.val+p.2.val)%2=1) : ∃ i, pair i=p := by
  revert p
  decide +kernel

def factor (i : Index) : ℤ[X] :=
  ∑ a ∈ range (level (pair i)), if a.Coprime (level (pair i)) then
    (a:ℤ[X]) * X ^ exponent (pair i) a else 0

def num : ℤ[X] := ∏ i, factor i

def den : ℕ := 7^70*29^81

theorem den_eq : (∏ i : Index, level (pair i)) = den := by
  rw [← List.toFinset_finRange, List.prod_toFinset _ (List.nodup_finRange _)]
  decide +kernel

theorem evaluate {R : Type*} [CommRing R] (x : R) (i : Index) :
    aeval x (factor i) = ∑ a ∈ range (level (pair i)), if a.Coprime (level (pair i)) then
      (a:R) * x ^ exponent (pair i) a else 0 := by
  rw [factor,map_sum]
  apply sum_congr rfl
  intro a _
  split_ifs <;> simp only [map_mul,map_natCast,map_pow,aeval_X,map_zero]

private noncomputable def oddCharacter (i : Index) : Character := parameter.symm (pair i)

private theorem as_range {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    firstBernoulli χ = (∑ a ∈ range N, (a : ℂ)*χ (a : ZMod N)) / N := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N =>
    rw [firstBernoulli,←Fin.sum_univ_eq_sum_range]
    congr 1
    apply sum_congr rfl
    intro j _
    change (j.val : ℂ) * χ j = (j.val : ℂ) * χ ((j.val : ℕ) : ZMod (N+1))
    rw [ZMod.natCast_zmod_val]

private theorem bernoulli_value (i : Index) :
    primitiveBernoulli (oddCharacter i) =
      aeval characterRoot (factor i) / (level (pair i) : ℂ) := by
  let χ := oddCharacter i
  have coord : parameter χ = pair i := parameter.apply_symm_apply _
  have lev : χ.conductor = level (pair i) := (conductor_eq χ).trans (congrArg level coord)
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  change firstBernoulli χ.primitiveCharacter = _
  rw [as_range,evaluate,←lev]
  congr 1
  apply sum_congr rfl
  intro a ha
  by_cases cop : a.Coprime χ.conductor
  · rw [ite_eq_left cop, primitive_value χ ((mem_range.mp ha).trans_le
      (Nat.le_of_dvd (by decide : 0<203) χ.conductor_dvd_level)) cop, coord]
  · rw [ite_eq_right cop,χ.primitiveCharacter.map_nonunit
      (fun u => cop ((ZMod.isUnit_iff_coprime ..).mp u)),mul_zero]

theorem actual_product :
    (∏ χ ∈ oddChars, primitiveBernoulli χ) = aeval characterRoot num / (den : ℂ) := by
  classical
  have indexed : (∏ i, primitiveBernoulli (oddCharacter i)) =
      ∏ χ ∈ oddChars, primitiveBernoulli χ := by
    apply prod_bij (fun i _ => oddCharacter i)
    · intro i _
      exact mem_filter.mpr ⟨mem_univ _, (odd_iff _).mpr (by simpa [oddCharacter] using pair_odd i)⟩
    · intro i _ k _ h
      exact pair_injective (parameter.symm.injective h)
    · intro χ h
      obtain ⟨i,hi⟩ := pair_surjective (parameter χ) ((odd_iff _).mp (mem_filter.mp h).2)
      exact ⟨i,mem_univ _,parameter.injective (by simpa [oddCharacter] using hi)⟩
    · intro i _; rfl
  rw [←indexed, num,map_prod,←den_eq,Nat.cast_prod,←Finset.prod_div_distrib]
  exact prod_congr rfl (fun i _ => bernoulli_value i)

section Radix

private def B : ℕ := 2^1152
private def M : ℕ := B^84-1

/-- A nonnegative combination of powers, evaluated against f and in radix B. -/
private inductive Raw (f : ℕ → ℂ) (n : ℕ) : ℂ → ℕ → ℕ → Prop
  | zero : Raw f n 0 0 0
  | atom (c i : ℕ) (h : i < n) : Raw f n (c*f i) (c*B^i) c
  | add {v w : ℂ} {a b s t : ℕ} (p : Raw f n v a s) (q : Raw f n w b t) :
      Raw f n (v+w) (a+b) (s+t)

variable {f : ℕ → ℂ} {n a b s t : ℕ} {v w : ℂ}

private theorem Raw.bound (p : Raw f n v a s) : a ≤ s*B^(n-1) := by
  induction p with
  | zero => simp
  | atom c i h =>
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<B) (by omega))
  | add _ _ h k => rw [Nat.add_mul]; exact Nat.add_le_add h k

private theorem Raw.step (p : Raw f (n+1) v a s) :
    ∃ (c x u : ℕ) (y : ℂ), v=c*f 0+y ∧ a=c+B*x ∧ s=c+u ∧
      Raw (fun i => f (i+1)) n y x u := by
  induction p with
  | zero => exact ⟨0,0,0,0,by simp,by simp,by simp,.zero⟩
  | atom c i h =>
    cases i with
    | zero => exact ⟨c,0,0,0,by simp,by simp,by simp,.zero⟩
    | succ i =>
      refine ⟨0,_,_,_,by simp,?_,by simp,Raw.atom c i (by omega)⟩
      rw [pow_succ]; ring
  | add _ _ p q =>
    obtain ⟨c,x,u,y,rfl,rfl,rfl,h⟩ := p
    obtain ⟨d,z,t,w,rfl,rfl,rfl,k⟩ := q
    exact ⟨c+d,_,_,_,by push_cast; ring,by ring,by ring,h.add k⟩

private theorem Raw.same (p : Raw f n v a s) (q : Raw f n w b t) (e : a=b)
    (h : s<B) (k : t<B) : v=w := by
  induction n generalizing f a b s t v w with
  | zero =>
    have trivial {V : ℂ} {x y : ℕ} (u : Raw f 0 V x y) : V = 0 := by
      induction u with
      | zero => rfl
      | atom _ _ hi => omega
      | add _ _ i j => rw [i,j,add_zero]
    exact (trivial p).trans (trivial q).symm
  | succ n ih =>
    obtain ⟨c,x,u,y,rfl,rfl,rfl,p'⟩ := p.step
    obtain ⟨d,z,r,b,rfl,rfl,rfl,q'⟩ := q.step
    have cd : c=d := by
      have hd := congrArg (· % B) e
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : c<B),Nat.mod_eq_of_lt (by omega : d<B)] at hd
      exact hd
    subst d
    have eq := Nat.eq_of_mul_eq_mul_left (by decide : 0<B) (Nat.add_left_cancel e)
    rw [ih p' q' eq (by omega) (by omega)]

private def Bound (v : ℂ) (a s : ℕ) : Prop :=
  ∃ x, Raw (fun i => characterRoot^i) 84 v x s ∧ x ≡ a [MOD M]

private theorem Bound.atom (c i : ℕ) : Bound (c * characterRoot^i) (c*B^i) c := by
  have spec : B^84 ≡ 1 [MOD M] := by decide +kernel
  have power : B^i ≡ B^(i%84) [MOD M] := by
    calc
      B^i = B^(i%84+84*(i/84)) := by rw [Nat.mod_add_div]
      _ = B^(i%84)*(B^84)^(i/84) := by rw [pow_add,pow_mul]
      _ ≡ B^(i%84)*1^(i/84) [MOD M] := (spec.pow _).mul_left _
      _ = B^(i%84) := by simp
  have root : characterRoot^(i%84) = characterRoot^i := by
    rw [root_order.eq_orderOf,pow_mod_orderOf]
  exact ⟨_,by rw [←root]; exact Raw.atom c (i%84) (by omega),power.symm.mul_left _⟩

private theorem Bound.add (p : Bound v a s) (q : Bound w b t) :
    Bound (v+w) (a+b) (s+t) := by
  obtain ⟨_,x,h⟩ := p
  obtain ⟨_,y,k⟩ := q
  exact ⟨_,x.add y,h.add k⟩

private theorem Bound.zero : Bound 0 0 0 := ⟨_,Raw.zero,Nat.ModEq.refl _⟩

private theorem Bound.mul (p : Bound v a s) (q : Bound w b t) :
    Bound (v*w) (a*b) (s*t) := by
  obtain ⟨u,x,h⟩ := p
  obtain ⟨z,y,k⟩ := q
  suffices aux : Bound (v*w) (u*z) (s*t) by
    obtain ⟨_,l,m⟩ := aux
    exact ⟨_,l,m.trans (h.mul k)⟩
  clear h k
  induction x with
  | zero => simp only [zero_mul]; exact .zero
  | atom c i hi =>
    induction y with
    | zero => simp only [mul_zero]; exact .zero
    | atom d j hj =>
      have e := Bound.atom (c*d) (i+j)
      rw [Nat.cast_mul,pow_add,pow_add] at e
      convert e using 1 <;> ring
    | add _ _ l m =>
      rw [mul_add,Nat.mul_add,Nat.mul_add]
      exact l.add m
  | add _ _ l m =>
    rw [add_mul,Nat.add_mul,Nat.add_mul]
    exact l.add m

private theorem Bound.reduce (p : Bound v a s) : Bound v (a%M) s := by
  obtain ⟨_,x,h⟩ := p
  exact ⟨_,x,by simpa [Nat.ModEq] using h⟩

private theorem Bound.eq (p : Bound v a s) (q : Bound w b t)
    (e : a%M=b%M) (h : s+1<B) (k : t+1<B) : v=w := by
  obtain ⟨u,x,l⟩ := p
  obtain ⟨z,y,m⟩ := q
  have less {r : ℕ} (hr : r+1<B) : r*B^(84-1) < M := by
    have hl : (r+1)*B^83 < B*B^83 :=
      Nat.mul_lt_mul_of_pos_right hr (by decide +kernel)
    rw [Nat.add_mul,one_mul,←pow_succ'] at hl
    change r * B^83 + B^83 < B^84 at hl
    unfold M
    change r * B^83 < B^84 - 1
    have hb : 0 < B^83 := by decide +kernel
    omega
  have e' : u%M=z%M := l.trans ((show a ≡ b [MOD M] from e).trans m.symm)
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt x.bound (less h)),
      Nat.mod_eq_of_lt (lt_of_le_of_lt y.bound (less k))] at e'
  exact x.same y e' (by omega) (by omega)

private def pack (p : Parameter) : List ℕ → ℕ
  | [] => 0
  | a :: rest =>
    if a.Coprime (level p) then a*B^(exponent p a)+pack p rest else pack p rest

private def mass (p : Parameter) : List ℕ → ℕ
  | [] => 0
  | a :: rest =>
    if a.Coprime (level p) then a+mass p rest else mass p rest

private theorem sum_packed (p : Parameter) (l : List ℕ) :
    Bound (l.map fun a => if a.Coprime (level p) then (a:ℂ)*characterRoot^(exponent p a)
      else 0).sum (pack p l) (mass p l) := by
  induction l with
  | nil => exact .zero
  | cons a l ih =>
    rw [pack,mass,List.map_cons,List.sum_cons]
    by_cases h : a.Coprime (level p)
    · simp only [ite_eq_left h]; exact (Bound.atom a _).add ih
    · simp only [ite_eq_right h,zero_add]; exact ih

private def product : List Index → ℕ
  | [] => 1
  | i :: rest => (pack (pair i) (List.range (level (pair i))) * product rest)%M

private def weight : List Index → ℕ
  | [] => 1
  | i :: rest => mass (pair i) (List.range (level (pair i))) * weight rest

private theorem product_packed (l : List Index) :
    Bound (l.map fun i => aeval characterRoot (factor i)).prod (product l) (weight l) := by
  induction l with
  | nil =>
    simpa only [List.map_nil,List.prod_nil,product,weight,pow_zero,mul_one,Nat.cast_one]
      using Bound.atom 1 0
  | cons i l ih =>
    have e := sum_packed (pair i) (List.range (level (pair i)))
    rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range] at e
    rw [product,weight,List.map_cons,List.prod_cons,evaluate]
    exact (e.mul ih).reduce

private def pos {R : Type*} [Semiring R] (x : R) := x^0+x^40+x^54+x^70
private def neg {R : Type*} [Semiring R] (x : R) := x^12+x^28+x^42+x^82

private theorem quart (i j k l : ℕ) :
    Bound (characterRoot^i+characterRoot^j+characterRoot^k+characterRoot^l)
      (B^i+B^j+B^k+B^l) 4 := by
  simpa only [Nat.cast_one,one_mul] using
    ((((Bound.atom 1 i).add (Bound.atom 1 j)).add (Bound.atom 1 k)).add (Bound.atom 1 l))

def cleared : ℕ := 2206639077718192646086656 * 2^83 * 7^69 * 29^80
private def allIndices := List.finRange 84

private theorem check :
    (pos B * product allIndices + neg B*cleared)%M = (neg B * product allIndices + pos B*cleared)%M ∧
    4*weight allIndices+4*cleared+1 < B := by decide +kernel

theorem evaluation : aeval characterRoot num = (cleared:ℂ) := by
  have p : Bound (pos characterRoot) (pos B) 4 := quart 0 40 54 70
  have q : Bound (neg characterRoot) (neg B) 4 := quart 12 28 42 82
  have a : Bound (aeval characterRoot num) (product allIndices) (weight allIndices) := by
    rw [num,map_prod,←List.toFinset_finRange,List.prod_toFinset _ (List.nodup_finRange _)]
    exact product_packed allIndices
  have k : Bound (cleared:ℂ) cleared cleared := by simpa only [pow_zero,mul_one] using Bound.atom cleared 0
  have e := ((p.mul a).add (q.mul k)).eq ((q.mul a).add (p.mul k)) check.1 check.2 check.2
  have h : pos characterRoot - neg characterRoot ≠ 0 := by
    rw [show pos characterRoot - neg characterRoot =
        (1-characterRoot^12)*(1-characterRoot^28)*(1-characterRoot^42) by
      unfold pos neg; ring]
    exact mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr (root_order.pow_ne_one_of_pos_of_lt (by decide) (by decide)).symm)
      (sub_ne_zero.mpr (root_order.pow_ne_one_of_pos_of_lt (by decide) (by decide)).symm))
      (sub_ne_zero.mpr (root_order.pow_ne_one_of_pos_of_lt (by decide) (by decide)).symm)
  apply mul_left_cancel₀ h
  linear_combination e

end Radix

theorem odd_product :
    (∏ χ ∈ oddChars, ‖primitiveBernoulli χ‖) =
        (2206639077718192646086656:ℝ)*2^84/406 := by
  rw [←norm_prod,actual_product,evaluation,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  unfold den cleared
  norm_num

#print axioms den_eq
#print axioms actual_product
#print axioms evaluation
#print axioms odd_product
end
end Proofs.Beal.VariableR203Bernoulli
