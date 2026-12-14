module

public import Proofs.Beal.VariableR1379Parity
public import Proofs.Beal.VariableR1379Smoothing
import Mathlib.Tactic

/-! # An integral product for the odd characters of conductor dividing 1379

Use 395 for every character nontrivial at 7 and 2 for the others.
Only the character with coordinates (0,65) needs the raw numerator.
Thus all 588 factors together introduce a single factor of 197.
-/

@[expose] public section
namespace Proofs.Beal.VariableR1379Bernoulli
open Finset DirichletCharacter VariableR1379Parity Polynomial
open VariableR1379Zeta (Character)
open VariableR1379Smoothing (integral as_range scaled)
open SeventeenParityValues (firstBernoulli)
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 2700000

abbrev Index := Fin 588

def pair (i : Index) : Parameter :=
  (⟨i.val / 98, by omega⟩, ⟨2*(i.val%98)+1-((i.val/98)%2), by omega⟩)

private theorem pair_odd (i : Index) : ((pair i).1.val+(pair i).2.val)%2=1 := by
  exact (show ∀ i : Index, ((pair i).1.val+(pair i).2.val)%2=1 by decide +kernel) i

private def coordIndex (p : Parameter) : Index := ⟨98*p.1.val+p.2.val/2,by omega⟩

private theorem pair_injective : Function.Injective pair :=
  Function.LeftInverse.injective (g := coordIndex)
    (show ∀ i : Index, coordIndex (pair i) = i by decide +kernel)

private theorem pair_surjective (p : Parameter) (h : (p.1.val+p.2.val)%2=1) : ∃ i, pair i=p :=
  ⟨coordIndex p, (show ∀ k : Parameter, (k.1.val+k.2.val)%2=1 → pair (coordIndex k) = k
    by decide +kernel) p h⟩

def shift (p : Parameter) : ℕ := if p.1.val = 0 then 2 else 395

def weight (i : Index) (a : ℕ) : ℕ :=
  if i = 32 then a else shift (pair i) * a / level (pair i)

def offset (i : Index) : ℕ :=
  if i = 32 then 0 else exponent (pair i) (shift (pair i))

def factor (i : Index) : ℤ[X] :=
  X ^ offset i * ∑ a ∈ range (level (pair i)), if a.Coprime (level (pair i)) then
    (weight i a:ℤ[X]) * X ^ exponent (pair i) a else 0

def multiplier (i : Index) : ℤ[X] :=
  if i = 32 then 1 else (shift (pair i) : ℤ[X]) * X ^ offset i - 1

def num : ℤ[X] := ∏ i, factor i
def mult : ℤ[X] := ∏ i, multiplier i

theorem evaluate {R : Type*} [CommRing R] (x : R) (i : Index) :
    aeval x (factor i) = x ^ offset i *
      ∑ a ∈ range (level (pair i)), if a.Coprime (level (pair i)) then
        (weight i a:R) * x ^ exponent (pair i) a else 0 := by
  rw [factor,map_mul,map_pow,aeval_X,map_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  split_ifs <;> simp only [map_mul,map_natCast,map_pow,aeval_X,map_zero]

private def oddCharacter (i : Index) : Character := parameter.symm (pair i)

private theorem weighted_value (i : Index) (χ : Character) [NeZero χ.conductor]
    (coord : parameter χ = pair i) :
    aeval characterRoot (factor i) = characterRoot ^ offset i *
      ∑ j : ZMod χ.conductor, (weight i j.val : ℂ) * χ.primitiveCharacter j := by
  have lev : χ.conductor = level (pair i) := (conductor_eq χ).trans (congrArg level coord)
  rw [as_range,evaluate,←lev]
  congr 1
  apply sum_congr rfl
  intro a ha
  by_cases cop : a.Coprime χ.conductor
  · rw [ite_eq_left cop, primitive_value χ ((mem_range.mp ha).trans_le
      (Nat.le_of_dvd (by decide : 0<1379) χ.conductor_dvd_level)) cop, coord]
  · rw [ite_eq_right cop,χ.primitiveCharacter.map_nonunit
      (fun u => cop ((ZMod.isUnit_iff_coprime ..).mp u)),mul_zero]

private theorem bernoulli_value (i : Index) :
    aeval characterRoot (factor i) = (if i = 32 then 197 else 1) *
      aeval characterRoot (multiplier i) * primitiveBernoulli (oddCharacter i) := by
  let χ := oddCharacter i
  have coord : parameter χ = pair i := parameter.apply_symm_apply _
  have lev : χ.conductor = level (pair i) := (conductor_eq χ).trans (congrArg level coord)
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [weighted_value i χ coord, multiplier]
  change _ = _ * _ * firstBernoulli χ.primitiveCharacter
  by_cases he : i = 32
  · have f : χ.conductor = 197 := lev.trans (by rw [he]; decide)
    have eq := scaled χ.primitiveCharacter
    rw [show (χ.conductor:ℂ) = 197 by rw [f]; norm_num] at eq
    simp only [offset,weight,ite_eq_left he,pow_zero,one_mul,map_one,mul_one,eq]
  · have cop : (shift (pair i)).Coprime χ.conductor := by
      rw [lev]
      exact (show ∀ p : Parameter, (shift p).Coprime (level p) by decide +kernel) _
    have small : shift (pair i) < 1379 := by unfold shift; split <;> decide
    have eq := integral χ.primitiveCharacter _ cop
    rw [primitive_value χ small cop,coord] at eq
    simp only [offset,weight,ite_eq_right he,one_mul,map_sub,map_mul,map_natCast,map_pow,aeval_X,map_one]
    rw [eq,←lev]

theorem actual_product :
    aeval characterRoot num = 197 * aeval characterRoot mult *
      ∏ χ ∈ oddChars, primitiveBernoulli χ := by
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
  have single : (∏ i : Index, (if i = 32 then (197 : ℂ) else 1)) = 197 := by simp
  rw [←indexed,num,mult,map_prod,map_prod]
  simp_rw [bernoulli_value,prod_mul_distrib,single]

#print axioms actual_product
end
end Proofs.Beal.VariableR1379Bernoulli
