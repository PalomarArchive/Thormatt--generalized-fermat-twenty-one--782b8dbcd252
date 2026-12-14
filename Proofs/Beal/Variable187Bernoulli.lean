module

public import Proofs.Beal.Variable187Parity
import all Proofs.Beal.SeventeenBernoulliProduct
import Mathlib.Tactic

/-! # Exact odd primitive Bernoulli product at conductor 187

Write t = z s for z = t⁶⁵ of order 16 and s = t¹⁶ of order 5.
Four coefficients over the existing sixteenth-root ring suffice for
each exact character sum. The product uses the primitive conductor
of each of the 80 odd characters.
-/

@[expose] public section
namespace Proofs.Beal.Variable187Bernoulli
open Finset DirichletCharacter Variable187Parity
open Variable187Zeta (Character)
open SeventeenParityValues (firstBernoulli)
open SeventeenBernoulliProduct (Coeff constant value monomial add mul
  value_constant value_add value_mul value_monomial)

def oddFactor : ℕ := 38816037673830728480329

noncomputable section

private noncomputable def z := characterRoot^65
private noncomputable def s := characterRoot^16

private theorem z_rel : z^8 = -1 := by
  rw [z, ← pow_mul, pow_eq_pow_of_modEq (by decide : 65*8 ≡ 40 [MOD 80])
    root_order.pow_eq_one, half_power]

private theorem s_rel : s^4 + s^3 + s^2 + s + 1 = 0 := by
  have hn : s-1 ≠ 0 := sub_ne_zero.mpr fun he =>
    (by decide : ¬80 ∣ 16) (root_order.dvd_of_pow_eq_one _ he)
  have h : s^5 = 1 := by
    rw [s,←pow_mul]
    exact (root_order.pow_eq_one_iff_dvd _).mpr (by decide)
  apply mul_left_cancel₀ hn
  linear_combination h

private abbrev D := Coeff
private abbrev V := D × D × D × D

private def insertTerm (a : ℤ) (e : ℕ) (b : D) := add b (monomial (e%16) a)

private theorem eval_insert (a : ℤ) (e : ℕ) (b : D) :
    value z (insertTerm a e b) = value z b + a*z^e := by
  have h : z^16 = 1 := by
    rw [z, ←pow_mul]
    exact (root_order.pow_eq_one_iff_dvd _).mpr (by decide)
  rw [insertTerm, value_add, value_monomial z z_rel, pow_eq_pow_of_modEq (Nat.mod_modEq e 16) h]

private def scalar (a : ℤ) : V := (constant a, constant 0, constant 0, constant 0)

private noncomputable def ev (a : V) : ℂ :=
  value z a.1 + s*value z a.2.1 + s^2*value z a.2.2.1 + s^3*value z a.2.2.2

private def insert (a : ℤ) (e : ℕ) (b : V) : V :=
  match e%5 with
  | 0 => (insertTerm a e b.1, b.2)
  | 1 => (b.1, insertTerm a e b.2.1, b.2.2)
  | 2 => (b.1, b.2.1, insertTerm a e b.2.2.1, b.2.2.2)
  | 3 => (b.1, b.2.1, b.2.2.1, insertTerm a e b.2.2.2)
  | _ => (insertTerm (-a) e b.1, insertTerm (-a) e b.2.1,
          insertTerm (-a) e b.2.2.1, insertTerm (-a) e b.2.2.2)

private theorem ev_scalar (a : ℤ) : ev (scalar a) = a := by
  simp [ev,scalar,value_constant]

private theorem ev_insert (a : ℤ) (e : ℕ) (b : V) :
    ev (insert a e b) = ev b + a*characterRoot^e := by
  have hs : s^5 = 1 := by
    rw [s,←pow_mul]
    exact (root_order.pow_eq_one_iff_dvd _).mpr (by decide)
  have eq : characterRoot^e = z^e*s^(e%5) := by
    rw [pow_eq_pow_of_modEq (Nat.mod_modEq e 5) hs, ← mul_pow]
    congr 1
    rw [z,s,←pow_add,show (65:ℕ)+16 = 80+1 by decide,pow_succ,root_order.pow_eq_one,one_mul]
  rw [eq]
  have lt := Nat.mod_lt e (by decide : 0 < 5)
  unfold insert
  generalize e%5=k at *
  interval_cases k <;> simp only [ev,eval_insert,Int.cast_neg] <;>
    first | ring1 | linear_combination -(a:ℂ)*z^e*s_rel

private def plus (a b : V) : V :=
  (add a.1 b.1, add a.2.1 b.2.1, add a.2.2.1 b.2.2.1, add a.2.2.2 b.2.2.2)

private def times (d : D) (a : V) : V :=
  (mul d a.1, mul d a.2.1, mul d a.2.2.1, mul d a.2.2.2)

private def turn (a : V) : V :=
  let n := mul (constant (-1)) a.2.2.2
  (n, add n a.1, add n a.2.1, add n a.2.2.1)

private def mult (a b : V) : V :=
  plus (times a.1 b) (turn (plus (times a.2.1 b)
    (turn (plus (times a.2.2.1 b) (turn (times a.2.2.2 b))))))

private theorem ev_plus (a b : V) : ev (plus a b) = ev a + ev b := by
  simp only [plus, ev, value_add]
  ring

private theorem ev_times (d : D) (a : V) : ev (times d a) = value z d * ev a := by
  simp only [times,ev,value_mul z z_rel]
  ring

private theorem ev_turn (a : V) : ev (turn a) = s*ev a := by
  simp only [turn,ev,value_mul z z_rel,value_constant,value_add, Int.cast_neg,Int.cast_one]
  linear_combination -(value z a.2.2.2)*s_rel

private theorem ev_mult (a b : V) : ev (mult a b) = ev a * ev b := by
  simp only [mult,ev_plus,ev_turn,ev_times]
  unfold ev
  ring

private abbrev Index := Fin 80

private def pair (i : Index) : Parameter :=
  (⟨i.val / 8, by omega⟩, ⟨2*(i.val%8)+1-((i.val/8)%2), by omega⟩)

private theorem pair_odd (i : Index) : ((pair i).1.val+(pair i).2.val)%2=1 := by
  exact (show ∀ i : Index, ((pair i).1.val+(pair i).2.val)%2=1 by decide +kernel) i

private theorem pair_injective : Function.Injective pair := by unfold Function.Injective; decide +kernel

private theorem pair_surjective (p : Parameter) (h : (p.1.val+p.2.val)%2=1) : ∃ i, pair i=p := by
  revert p
  decide +kernel

private def sumCoeffs (p : Parameter) : List ℕ → V
  | [] => scalar 0
  | a :: rest =>
    if a.Coprime (level p) then insert a (exponent p a) (sumCoeffs p rest)
    else sumCoeffs p rest

private def numerator (i : Index) := sumCoeffs (pair i) (List.range (level (pair i)))

private theorem eval_sum (p : Parameter) (l : List ℕ) :
    ev (sumCoeffs p l) =
      (l.map fun a => if a.Coprime (level p) then (a:ℂ)*characterRoot^(exponent p a) else 0).sum := by
  induction l with
  | nil => simp [sumCoeffs,ev_scalar]
  | cons a l ih =>
    rw [sumCoeffs, List.map_cons, List.sum_cons]
    by_cases cop : a.Coprime (level p)
    · rw [ite_eq_left cop, ite_eq_left cop, ev_insert, ih, add_comm, Int.cast_natCast]
    · rw [ite_eq_right cop, ite_eq_right cop, zero_add, ih]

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
      ev (numerator i) / (level (pair i) : ℂ) := by
  let χ := oddCharacter i
  have coord : parameter χ = pair i := parameter.apply_symm_apply _
  have lev : χ.conductor = level (pair i) := (conductor_eq χ).trans (congrArg level coord)
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  change firstBernoulli χ.primitiveCharacter = _
  rw [as_range,numerator,eval_sum,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,←lev]
  congr 1
  apply sum_congr rfl
  intro a ha
  by_cases cop : a.Coprime χ.conductor
  · rw [ite_eq_left cop, primitive_value χ ((mem_range.mp ha).trans_le
      (Nat.le_of_dvd (by decide : 0<187) χ.conductor_dvd_level)) cop, coord]
  · rw [ite_eq_right cop,χ.primitiveCharacter.map_nonunit
      (fun u => cop ((ZMod.isUnit_iff_coprime ..).mp u)),mul_zero]

private def prodCoeffs : List Index → V
  | [] => scalar 1
  | i :: rest => mult (numerator i) (prodCoeffs rest)

private def denominator (l : List Index) : ℕ := (l.map (fun i => level (pair i))).prod

private theorem eval_prod (l : List Index) :
    (l.map fun i => primitiveBernoulli (oddCharacter i)).prod =
      ev (prodCoeffs l) / (denominator l : ℂ) := by
  induction l with
  | nil => simp [denominator,prodCoeffs,ev_scalar]
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,bernoulli_value,ih,prodCoeffs,ev_mult]
    simp only [denominator,List.map_cons,List.prod_cons,Nat.cast_mul]
    ring

private def allIndices := List.finRange 80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem product_certificate :
    mult (scalar 748) (prodCoeffs allIndices) =
      scalar ((2:ℤ)^80 * (oddFactor:ℤ) * (denominator allIndices:ℤ)) := by
  decide +kernel

/-- The signed product uses the character at its primitive conductor. -/
theorem actual_product :
    (∏ χ ∈ oddChars, primitiveBernoulli χ) = 2^80 * (oddFactor : ℂ) / 748 := by
  classical
  have indexed : (allIndices.map fun i => primitiveBernoulli (oddCharacter i)).prod =
      ∏ χ ∈ oddChars, primitiveBernoulli χ := by
    rw [allIndices, ← List.prod_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    apply prod_bij (fun i _ => oddCharacter i)
    · intro i _
      exact mem_filter.mpr ⟨mem_univ _, (odd_iff _).mpr (by simpa [oddCharacter] using pair_odd i)⟩
    · intro i _ k _ h
      exact pair_injective (parameter.symm.injective h)
    · intro χ h
      obtain ⟨i,hi⟩ := pair_surjective (parameter χ) ((odd_iff _).mp (mem_filter.mp h).2)
      exact ⟨i,mem_univ _,parameter.injective (by simpa [oddCharacter] using hi)⟩
    · intro i _; rfl
  have numeric := congrArg ev product_certificate
  rw [ev_mult, ev_scalar, ev_scalar] at numeric
  push_cast at numeric
  rw [←indexed, eval_prod]
  have hd : denominator allIndices ≠ 0 := by decide +kernel
  apply (div_eq_div_iff (by exact_mod_cast hd) (by norm_num : (748:ℂ)≠0)).mpr
  linear_combination numeric

theorem odd_product :
    (∏ χ ∈ oddChars, ‖primitiveBernoulli χ‖) = 2^80 * (oddFactor : ℝ) / 748 := by
  rw [←norm_prod,actual_product]
  simp [norm_pow]

#print axioms actual_product
#print axioms odd_product

end
end Proofs.Beal.Variable187Bernoulli
