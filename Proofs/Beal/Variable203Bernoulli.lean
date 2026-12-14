module

public import Proofs.Beal.Variable203Parity
import Mathlib.Tactic

/-! # Odd Bernoulli product for the degree-24 tame field

Exactly twelve characters are odd. Compute their primitive sums
in the basis 1,t,t²,t³ for a twelfth root of unity. The identity
t⁴=t²−1 suffices for every operation.
-/

@[expose] public section
namespace Proofs.Beal.Variable203Bernoulli
open Finset DirichletCharacter Variable203Parity Variable203Field
open SeventeenParityValues (firstBernoulli)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

private theorem relation : characterRoot^4=characterRoot^2-1 := by
  have hn : characterRoot^2 ≠ -1 := by
    intro h
    have e : characterRoot^4=1 := by rw [show 4=2*2 by decide,pow_mul,h]; norm_num
    exact (by decide : ¬12 ∣ 4) (root_order.dvd_of_pow_eq_one _ e)
  have f : (characterRoot^2+1)*(characterRoot^4-characterRoot^2+1) = 0 := by
    linear_combination half_power
  have h := (mul_eq_zero.mp f).resolve_left (by intro e; apply hn; linear_combination e)
  linear_combination h

private abbrev V := ℤ × ℤ × ℤ × ℤ

private def zeroTerm (a : ℤ) : V := (a,0,0,0)

private def add (a b : V) : V :=
  (a.1+b.1, a.2.1+b.2.1, a.2.2.1+b.2.2.1, a.2.2.2+b.2.2.2)

private def scalar (n : ℤ) (a : V) : V :=
  (n*a.1,n*a.2.1,n*a.2.2.1,n*a.2.2.2)

private def turn (a : V) : V := (-a.2.2.2,a.1,a.2.1+a.2.2.2,a.2.2.1)

private def term (a : ℤ) : ℕ → V
  | 0 => zeroTerm a
  | n+1 => turn (term a n)

private def multiply (a b : V) : V :=
  add (scalar a.1 b) (turn (add (scalar a.2.1 b) (turn
    (add (scalar a.2.2.1 b) (turn (scalar a.2.2.2 b))))))

private def value (a : V) : ℂ :=
  a.1 + characterRoot * a.2.1 + characterRoot^2 * a.2.2.1 + characterRoot^3 * a.2.2.2

private theorem eval_zero (a : ℤ) : value (zeroTerm a) = a := by simp [value,zeroTerm]

private theorem eval_add (a b : V) : value (add a b) = value a + value b := by
  simp [value,add]
  ring

private theorem eval_scalar (n : ℤ) (a : V) : value (scalar n a) = n * value a := by
  simp [value,scalar]
  ring

private theorem eval_turn (a : V) : value (turn a) = characterRoot * value a := by
  simp [value,turn]
  linear_combination -(a.2.2.2:ℂ) * relation

private theorem eval_term (a : ℤ) (n : ℕ) : value (term a n) = a*characterRoot^n := by
  induction n with
  | zero => simp [term,eval_zero]
  | succ n ih => rw [term,eval_turn,ih,pow_succ]; ring

private theorem eval_multiply (a b : V) : value (multiply a b) = value a * value b := by
  simp only [multiply,eval_add,eval_turn,eval_scalar]
  unfold value
  ring

private abbrev Index := Fin 12

private def pair (i : Index) : Parameter :=
  (⟨i.val / 2, by omega⟩, ⟨2*(i.val%2)+1-((i.val/2)%2), by omega⟩)

private theorem pair_odd (i : Index) : ((pair i).1.val+(pair i).2.val)%2=1 := by
  exact (show ∀ i : Index, ((pair i).1.val+(pair i).2.val)%2=1 by decide +kernel) i

private theorem pair_injective : Function.Injective pair := by unfold Function.Injective; decide +kernel

private theorem pair_surjective (p : Parameter) (h : (p.1.val+p.2.val)%2=1) : ∃ i, pair i=p := by
  revert p
  decide +kernel

private def sumCoeffs (p : Parameter) : List ℕ → V
  | [] => zeroTerm 0
  | a :: rest =>
    if a.Coprime (level p) then add (term a (exponent p a)) (sumCoeffs p rest)
    else sumCoeffs p rest

private def numerator (i : Index) := sumCoeffs (pair i) (List.range (level (pair i)))

private theorem eval_sum (p : Parameter) (l : List ℕ) :
    value (sumCoeffs p l) =
      (l.map fun a => if a.Coprime (level p) then (a:ℂ)*characterRoot^(exponent p a) else 0).sum := by
  induction l with
  | nil => simp [sumCoeffs,eval_zero]
  | cons a l ih =>
    rw [sumCoeffs, List.map_cons, List.sum_cons]
    by_cases cop : a.Coprime (level p)
    · rw [ite_eq_left cop, ite_eq_left cop, eval_add, eval_term, ih, Int.cast_natCast]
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
      value (numerator i) / (level (pair i) : ℂ) := by
  let χ := oddCharacter i
  have coord : parameter χ = pair i := parameter.apply_symm_apply _
  have lev : χ.1.conductor = level (pair i) := (conductor_eq χ).trans (congrArg level coord)
  let : NeZero χ.1.conductor := ⟨χ.1.conductor_ne_zero⟩
  change firstBernoulli χ.1.primitiveCharacter = _
  rw [as_range,numerator,eval_sum,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,←lev]
  congr 1
  apply sum_congr rfl
  intro a ha
  by_cases cop : a.Coprime χ.1.conductor
  · rw [ite_eq_left cop, primitive_value χ ((mem_range.mp ha).trans_le
      (Nat.le_of_dvd (by decide : 0<203) χ.1.conductor_dvd_level)) cop, coord]
  · rw [ite_eq_right cop,χ.1.primitiveCharacter.map_nonunit
      (fun u => cop ((ZMod.isUnit_iff_coprime ..).mp u)),mul_zero]

private def prodCoeffs : List Index → V
  | [] => zeroTerm 1
  | i :: rest => multiply (numerator i) (prodCoeffs rest)

private def denominator (l : List Index) : ℕ := (l.map (fun i => level (pair i))).prod

private theorem eval_prod (l : List Index) :
    (l.map fun i => primitiveBernoulli (oddCharacter i)).prod =
      value (prodCoeffs l) / (denominator l : ℂ) := by
  induction l with
  | nil => simp [denominator,prodCoeffs,eval_zero]
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,bernoulli_value,ih,prodCoeffs,eval_multiply]
    simp only [denominator,List.map_cons,List.prod_cons,Nat.cast_mul]
    ring


private def allIndices := List.finRange 12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3200000 in
private theorem product_certificate :
    multiply (zeroTerm 7) (prodCoeffs allIndices) =
      zeroTerm ((294912:ℤ) * (denominator allIndices:ℤ)) := by
  decide +kernel

/-- The signed product uses the character at its primitive conductor. -/
theorem actual_product :
    (∏ χ ∈ oddChars, primitiveBernoulli χ) = 294912 / 7 := by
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
  have numeric := congrArg value product_certificate
  rw [eval_multiply, eval_zero, eval_zero] at numeric
  push_cast at numeric
  rw [←indexed, eval_prod]
  have hd : denominator allIndices ≠ 0 := by decide +kernel
  apply (div_eq_div_iff (by exact_mod_cast hd) (by norm_num : (7:ℂ)≠0)).mpr
  linear_combination numeric

theorem odd_product :
    (∏ χ ∈ oddChars, ‖primitiveBernoulli χ‖) = 294912 / 7 := by
  rw [←norm_prod,actual_product]
  norm_num

#print axioms actual_product
#print axioms odd_product

end
end Proofs.Beal.Variable203Bernoulli
