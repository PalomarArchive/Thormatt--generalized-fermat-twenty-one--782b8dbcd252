module

public import Proofs.Beal.Variable119Parity
import all Proofs.Beal.NinetySevenBernoulliProduct
import Mathlib.Tactic

/-! # Exact odd Bernoulli product for conductor 119

Use the quadratic tower for 48th roots of unity. The primitive product
has denominator 476 after extracting the factor 2^48.
-/

@[expose] public section
namespace Proofs.Beal.Variable119Bernoulli
open Finset DirichletCharacter Variable119Parity
open Variable119Zeta (Character)
open SeventeenParityValues (firstBernoulli)
open NinetySevenBernoulliProduct (Coeff coeffDecEq constant value relation insertTerm
  add multiply eval_constant eval_add eval_multiply eval_insert)

def oddFactor : ℕ := 1238459625

noncomputable section
private instance : DecidableEq (Coeff 3) := coeffDecEq 3

private theorem root_relation : relation 3 characterRoot := by
  have ne : characterRoot^8 ≠ -1 := by
    intro h
    have eq : characterRoot^16=1 := by rw [show 16=8*2 by decide,pow_mul,h]; norm_num
    exact (by decide : ¬48 ∣ 16) (root_order.dvd_of_pow_eq_one _ eq)
  have factor : (characterRoot^8+1)*((characterRoot^8)^2-characterRoot^8+1)=0 := by
    linear_combination half_power
  have h := (mul_eq_zero.mp factor).resolve_left (by intro q; apply ne; linear_combination q)
  simp only [relation]
  ring_nf at h ⊢
  linear_combination h

private abbrev Index := Fin 48

private def pair (i : Index) : Parameter :=
  (⟨i.val / 8, by omega⟩, ⟨2*(i.val%8)+1-((i.val/8)%2), by omega⟩)

private theorem pair_odd (i : Index) : ((pair i).1.val+(pair i).2.val)%2=1 := by
  exact (show ∀ i : Index, ((pair i).1.val+(pair i).2.val)%2=1 by decide +kernel) i

private theorem pair_injective : Function.Injective pair := by unfold Function.Injective; decide +kernel

private theorem pair_surjective (p : Parameter) (h : (p.1.val+p.2.val)%2=1) : ∃ i, pair i=p := by
  revert p
  decide +kernel

private def sumCoeffs (p : Parameter) : List ℕ → Coeff 3
  | [] => constant 3 0
  | a :: rest =>
    if a.Coprime (level p) then insertTerm 3 a (exponent p a) (sumCoeffs p rest)
    else sumCoeffs p rest

private def numerator (i : Index) := sumCoeffs (pair i) (List.range (level (pair i)))

private theorem eval_sum (p : Parameter) (l : List ℕ) :
    value 3 characterRoot (sumCoeffs p l) =
      (l.map fun a => if a.Coprime (level p) then (a:ℂ)*characterRoot^(exponent p a) else 0).sum := by
  induction l with
  | nil => simp [sumCoeffs,eval_constant]
  | cons a l ih =>
    rw [sumCoeffs, List.map_cons, List.sum_cons]
    by_cases cop : a.Coprime (level p)
    · rw [ite_eq_left cop, ite_eq_left cop, eval_insert _ _ root_relation, ih, add_comm, Int.cast_natCast]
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
      value 3 characterRoot (numerator i) / (level (pair i) : ℂ) := by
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
      (Nat.le_of_dvd (by decide : 0<119) χ.conductor_dvd_level)) cop, coord]
  · rw [ite_eq_right cop,χ.primitiveCharacter.map_nonunit
      (fun u => cop ((ZMod.isUnit_iff_coprime ..).mp u)),mul_zero]

private def prodCoeffs : List Index → Coeff 3
  | [] => constant 3 1
  | i :: rest => multiply 3 (numerator i) (prodCoeffs rest)

private def denominator (l : List Index) : ℕ := (l.map (fun i => level (pair i))).prod

private theorem eval_prod (l : List Index) :
    (l.map fun i => primitiveBernoulli (oddCharacter i)).prod =
      value 3 characterRoot (prodCoeffs l) / (denominator l : ℂ) := by
  induction l with
  | nil => simp [denominator,prodCoeffs,eval_constant]
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,bernoulli_value,ih,prodCoeffs,eval_multiply _ _ root_relation]
    simp only [denominator,List.map_cons,List.prod_cons,Nat.cast_mul]
    ring


private def allIndices := List.finRange 48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3200000 in
private theorem product_certificate :
    multiply 3 (constant 3 476) (prodCoeffs allIndices) =
      constant 3 ((2:ℤ)^48 * (oddFactor:ℤ) * (denominator allIndices:ℤ)) := by
  decide +kernel

/-- The signed product uses the character at its primitive conductor. -/
theorem actual_product :
    (∏ χ ∈ oddChars, primitiveBernoulli χ) = 2^48 * (oddFactor : ℂ) / 476 := by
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
  have numeric := congrArg (value 3 characterRoot) product_certificate
  rw [eval_multiply 3 _ root_relation, eval_constant, eval_constant] at numeric
  push_cast at numeric
  rw [←indexed, eval_prod]
  have hd : denominator allIndices ≠ 0 := by decide +kernel
  apply (div_eq_div_iff (by exact_mod_cast hd) (by norm_num : (476:ℂ)≠0)).mpr
  linear_combination numeric

theorem odd_product :
    (∏ χ ∈ oddChars, ‖primitiveBernoulli χ‖) = 2^48 * (oddFactor : ℝ) / 476 := by
  rw [←norm_prod,actual_product]
  simp [norm_pow]

#print axioms actual_product
#print axioms odd_product

end
end Proofs.Beal.Variable119Bernoulli
