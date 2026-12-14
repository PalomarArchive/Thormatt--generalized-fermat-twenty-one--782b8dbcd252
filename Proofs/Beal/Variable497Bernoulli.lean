module

public import Proofs.Beal.Variable497Parity
import Mathlib.Tactic

/-! # A polynomial for the primitive odd product at conductor 497

The product has 210 factors. Clear each denominator using the actual
conductor of the character. We retain a single integral polynomial so
that it can later be specialized without estimating the product.
-/

@[expose] public section
namespace Proofs.Beal.Variable497Bernoulli
open Finset DirichletCharacter Variable497Parity Polynomial
open Variable497Zeta (Character)
open SeventeenParityValues (firstBernoulli)
open scoped ComplexConjugate
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

abbrev Index := Fin 210

def pair (i : Index) : Parameter :=
  (⟨i.val / 35, by omega⟩, ⟨2*(i.val%35)+1-((i.val/35)%2), by omega⟩)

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

def den : ℕ := 7^175*71^207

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
      (Nat.le_of_dvd (by decide : 0<497) χ.conductor_dvd_level)) cop, coord]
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

theorem odd_product :
    (∏ χ ∈ oddChars, ‖primitiveBernoulli χ‖) = ‖aeval characterRoot num‖ / (den : ℝ) := by
  rw [←norm_prod,actual_product,norm_div,Complex.norm_natCast]

#print axioms den_eq
#print axioms actual_product
#print axioms odd_product
end
end Proofs.Beal.Variable497Bernoulli
