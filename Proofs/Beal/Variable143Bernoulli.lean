module

public import Proofs.Beal.Variable143Parity
import all Proofs.Beal.NinetySevenBernoulliProduct
import Mathlib.Tactic

/-! # The odd primitive product in the field of 60th roots

Use t = z s, with z = t²⁵ of order 12 and s = t³⁶ of order five.
The four coefficients in the basis 1,s,s²,s³ lie in the quadratic
tower already used for the conductor-485 calculation. All integer
arithmetic, including the product of the 60 factors, is kernel checked.
-/

@[expose] public section
namespace Proofs.Beal.Variable143Bernoulli
open Finset DirichletCharacter Variable143Parity
open Variable143Zeta (Character)
open SeventeenParityValues (firstBernoulli)
open NinetySevenBernoulliProduct (Coeff coeffDecEq constant value relation insertTerm
  add multiply eval_constant eval_add eval_multiply eval_insert)

def oddFactor : ℕ := 36027143124175

noncomputable section

private noncomputable def z := characterRoot^25
private noncomputable def s := characterRoot^36

private theorem z_rel : relation 1 z := by
  have h : (z^2)^3 = -1 := by
    rw [z, ← pow_mul, ← pow_mul, pow_eq_pow_of_modEq (by decide : 25*2*3 ≡ 30 [MOD 60])
      root_order.pow_eq_one, half_power]
  have hn : z^2+1 ≠ 0 := by
    intro he
    have h₂ : (z^2)^2 = 1 := by rw [eq_neg_of_add_eq_zero_left he]; norm_num
    rw [z,← pow_mul,← pow_mul] at h₂
    exact (by decide : ¬60 ∣ 25*2*2) (root_order.dvd_of_pow_eq_one _ h₂)
  have f : (z^2+1)*((z^2)^2-z^2+1) = 0 := by linear_combination h
  have q := (mul_eq_zero.mp f).resolve_left hn
  change (z^2)^2 = z^2-1
  linear_combination q

private theorem s_rel : s^4 + s^3 + s^2 + s + 1 = 0 := by
  have hn : s-1 ≠ 0 := sub_ne_zero.mpr fun he =>
    (by decide : ¬60 ∣ 36) (root_order.dvd_of_pow_eq_one _ he)
  have h : s^5 = 1 := by
    rw [s,←pow_mul]
    exact (root_order.pow_eq_one_iff_dvd _).mpr (by decide)
  apply mul_left_cancel₀ hn
  linear_combination h

private abbrev D := Coeff 1
private abbrev V := D × D × D × D
private instance : DecidableEq D := coeffDecEq 1

private def scalar (a : ℤ) : V := (constant 1 a, constant 1 0, constant 1 0, constant 1 0)

private noncomputable def ev (a : V) : ℂ :=
  value 1 z a.1 + s*value 1 z a.2.1 + s^2*value 1 z a.2.2.1 + s^3*value 1 z a.2.2.2

private def insert (a : ℤ) (e : ℕ) (b : V) : V :=
  match e%5 with
  | 0 => (insertTerm 1 a e b.1, b.2)
  | 1 => (b.1, insertTerm 1 a e b.2.1, b.2.2)
  | 2 => (b.1, b.2.1, insertTerm 1 a e b.2.2.1, b.2.2.2)
  | 3 => (b.1, b.2.1, b.2.2.1, insertTerm 1 a e b.2.2.2)
  | _ => (insertTerm 1 (-a) e b.1, insertTerm 1 (-a) e b.2.1,
          insertTerm 1 (-a) e b.2.2.1, insertTerm 1 (-a) e b.2.2.2)

private theorem ev_scalar (a : ℤ) : ev (scalar a) = a := by
  simp [ev,scalar,eval_constant]

private theorem ev_insert (a : ℤ) (e : ℕ) (b : V) :
    ev (insert a e b) = ev b + a*characterRoot^e := by
  have hs : s^5 = 1 := by
    rw [s,←pow_mul]
    exact (root_order.pow_eq_one_iff_dvd _).mpr (by decide)
  have eq : characterRoot^e = z^e*s^(e%5) := by
    rw [pow_eq_pow_of_modEq (Nat.mod_modEq e 5) hs, ← mul_pow]
    congr 1
    rw [z,s,←pow_add,show (25:ℕ)+36 = 60+1 by decide,pow_succ,root_order.pow_eq_one,one_mul]
  rw [eq]
  have lt := Nat.mod_lt e (by decide : 0 < 5)
  unfold insert
  generalize e%5=k at *
  interval_cases k <;> simp only [ev,eval_insert _ _ z_rel,Int.cast_neg] <;>
    first | ring1 | linear_combination -(a:ℂ)*z^e*s_rel

private def plus (a b : V) : V :=
  (add 1 a.1 b.1, add 1 a.2.1 b.2.1, add 1 a.2.2.1 b.2.2.1, add 1 a.2.2.2 b.2.2.2)

private def times (d : D) (a : V) : V :=
  (multiply 1 d a.1, multiply 1 d a.2.1, multiply 1 d a.2.2.1, multiply 1 d a.2.2.2)

private def turn (a : V) : V :=
  let n := multiply 1 (constant 1 (-1)) a.2.2.2
  (n, add 1 n a.1, add 1 n a.2.1, add 1 n a.2.2.1)

private def mult (a b : V) : V :=
  plus (times a.1 b) (turn (plus (times a.2.1 b)
    (turn (plus (times a.2.2.1 b) (turn (times a.2.2.2 b))))))

private theorem ev_plus (a b : V) : ev (plus a b) = ev a + ev b := by
  simp only [plus, ev, eval_add]
  ring

private theorem ev_times (d : D) (a : V) : ev (times d a) = value 1 z d * ev a := by
  simp only [times,ev,eval_multiply _ _ z_rel]
  ring

private theorem ev_turn (a : V) : ev (turn a) = s*ev a := by
  simp only [turn,ev,eval_multiply _ _ z_rel,eval_constant,eval_add, Int.cast_neg,Int.cast_one]
  linear_combination -(value 1 z a.2.2.2)*s_rel

private theorem ev_mult (a b : V) : ev (mult a b) = ev a * ev b := by
  simp only [mult,ev_plus,ev_turn,ev_times]
  unfold ev
  ring

private abbrev Index := Fin 60

private def pair (i : Index) : Parameter :=
  (⟨i.val / 6, by omega⟩, ⟨2*(i.val%6)+1-((i.val/6)%2), by omega⟩)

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
      (Nat.le_of_dvd (by decide : 0<143) χ.conductor_dvd_level)) cop, coord]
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



private def allIndices := List.finRange 60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem product_certificate :
    mult (scalar 572) (prodCoeffs allIndices) =
      scalar ((2:ℤ)^60 * (oddFactor:ℤ) * (denominator allIndices:ℤ)) := by
  decide +kernel

/-- The signed product uses the character at its primitive conductor. -/
theorem actual_product :
    (∏ χ ∈ oddChars, primitiveBernoulli χ) = 2^60 * (oddFactor : ℂ) / 572 := by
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
  apply (div_eq_div_iff (by exact_mod_cast hd) (by norm_num : (572:ℂ)≠0)).mpr
  linear_combination numeric

theorem odd_product :
    (∏ χ ∈ oddChars, ‖primitiveBernoulli χ‖) = 2^60 * (oddFactor : ℝ) / 572 := by
  rw [←norm_prod,actual_product]
  simp [norm_pow]

#print axioms actual_product
#print axioms odd_product

end
end Proofs.Beal.Variable143Bernoulli
