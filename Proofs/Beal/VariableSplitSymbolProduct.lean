module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic

/-! # Cyclic products for one Steinberg pair

Given a primitive q-th root ξ and β^q = 1 − u^q, the normalized
prefix Pᵢ(u)/βⁱ is periodic in i. Its q-th power is the ratio of
the weighted products G(ξⁱu)/G(u).
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolProduct
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 600000

variable {L : Type*} [Field L]

/-- The factor indexed by zero contributes one. -/
def G (q : ℕ) (ξ u : L) := ∏ i ∈ range q, (1 - ξ^i * u)^i

def P (ξ u : L) (n : ℕ) := ∏ i ∈ range n, (1 - ξ^i * u)

def normalized (ξ u β : L) (n : ℕ) := P ξ u n / β^n

theorem map_G {K : Type*} [Field K] (f : L →+* K) (q : ℕ) (ξ u : L) :
    f (G q ξ u) = G q (f ξ) (f u) := by
  simp only [G,map_prod,map_pow,map_sub,map_one,map_mul]

theorem map_normalized {K : Type*} [Field K] (f : L →+* K) (ξ u β : L) (i : ℕ) :
    f (normalized ξ u β i) = normalized (f ξ) (f u) (f β) i := by
  simp only [normalized,P,map_div₀,map_prod,map_pow,map_sub,map_one,map_mul]

theorem P_add (ξ u : L) (i j : ℕ) :
    P ξ u (i+j) = P ξ u i * P ξ (ξ^i*u) j := by
  unfold P
  rw [prod_range_add]
  congr 1
  exact prod_congr rfl fun k _ => by rw [pow_add,mul_comm (ξ^i),mul_assoc]

theorem normalized_add (ξ u β : L) (i j : ℕ) :
    normalized ξ u β (i+j) = normalized ξ u β i * normalized ξ (ξ^i*u) β j := by
  rw [normalized,P_add,pow_add,normalized,normalized,div_mul_div_comm]

theorem normalized_succ (ξ u β : L) (i : ℕ) :
    normalized ξ u β (i+1) = normalized ξ u β i * ((1-ξ^i*u)/β) := by
  simp only [normalized,P,prod_range_succ,pow_succ,div_mul_div_comm]

theorem normalized_scale (ξ u β t : L) (n : ℕ) :
    normalized ξ u (t*β) n = normalized ξ u β n / t^n := by
  simp only [normalized,mul_pow,div_eq_mul_inv,mul_inv]
  ac_rfl

variable {q : ℕ} {ξ u β : L} (prim : IsPrimitiveRoot ξ q)

include prim

theorem cycle [NeZero q] (u : L) : P ξ u q = 1 - u^q := by
  classical
  have pos := NeZero.pos q
  have prod := prim.pow_sub_pow_eq_prod_sub_mul (1:L) u pos
  rw [one_pow] at prod
  rw [prod]
  apply prod_bij (fun i _ => ξ^i)
  · intro i _
    rw [mem_nthRootsFinset pos,pow_right_comm,prim.pow_eq_one,one_pow]
  · exact fun _ hi _ hj => prim.pow_inj (mem_range.mp hi) (mem_range.mp hj)
  · intro y hy
    obtain ⟨i,hi,h⟩ := prim.eq_pow_of_pow_eq_one ((mem_nthRootsFinset pos 1).mp hy)
    exact ⟨i,mem_range.mpr hi,h⟩
  · exact fun _ _ => rfl

theorem G_one_ne : G q ξ 1 ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  by_cases h : i = 0
  · simp [h]
  rw [mul_one]
  exact pow_ne_zero _ (sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt h (mem_range.mp hi)).symm)

theorem twist (u : L) (i : ℕ) : (ξ^i*u)^q = u^q := by
  rw [mul_pow,pow_right_comm,prim.pow_eq_one,one_pow,one_mul]

theorem factor_ne (hu : 1 - u^q ≠ 0) (i : ℕ) : 1 - ξ^i*u ≠ 0 := by
  intro e
  apply hu
  rw [←twist prim u i,←sub_eq_zero.mp e,one_pow,sub_self]

theorem G_ne (hu : 1 - u^q ≠ 0) : G q ξ u ≠ 0 :=
  prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (factor_ne prim hu i))

theorem normalized_ne (pair : β^q = 1 - u^q) (hb : β ≠ 0) (i : ℕ) :
    normalized ξ u β i ≠ 0 := by
  have hu := pair ▸ pow_ne_zero q hb
  exact div_ne_zero (prod_ne_zero_iff.mpr (fun j _ => factor_ne prim hu j)) (pow_ne_zero i hb)

variable [NeZero q]

theorem periodic (pair : β^q = 1 - u^q) (hb : β ≠ 0) :
    Function.Periodic (normalized ξ u β) q := by
  intro i
  rw [normalized_add]
  simp only [normalized,cycle prim,twist prim,←pair,div_self (pow_ne_zero q hb),mul_one]

/-- Concatenation in residue exponents, including a possible carry. -/
theorem concat (pair : β^q = 1 - u^q) (hb : β ≠ 0) (i j : ZMod q) :
    normalized ξ u β (i+j).val =
      normalized ξ u β i.val * normalized ξ (ξ^i.val*u) β j.val := by
  rw [ZMod.val_add,(periodic prim pair hb).map_mod_nat,normalized_add]

/-- Move one step around the orbit, retaining all factors even at zeros. -/
theorem shift (u : L) : G q ξ (ξ*u) * (1-u^q) = G q ξ u * (1-u)^q := by
  have hs : P ξ (ξ*u) q = 1-u^q := by rw [cycle prim,mul_pow,prim.pow_eq_one,one_mul]
  calc
    _ = ∏ i ∈ range q, (1-ξ^(i+1)*u)^(i+1) := by
      rw [←hs,G,P,←prod_mul_distrib]
      exact prod_congr rfl fun i _ => by rw [pow_succ,pow_succ,mul_assoc]
    _ = ∏ i ∈ range (q+1), (1-ξ^i*u)^i := by
      rw [prod_range_succ',pow_zero,mul_one]
    _ = _ := by rw [prod_range_succ,prim.pow_eq_one,one_mul,G]

theorem ratio (hu : 1-u^q ≠ 0) : G q ξ (ξ*u) / G q ξ u = (1-u)^q / (1-u^q) := by
  rw [div_eq_div_iff (G_ne prim hu) hu,shift prim,mul_comm]

theorem ratio_pow (pair : β^q = 1-u^q) (hb : β ≠ 0) (i : ℕ) :
    G q ξ (ξ^i*u) / G q ξ u = (normalized ξ u β i)^q := by
  have hu : 1-u^q ≠ 0 := pair ▸ pow_ne_zero q hb
  induction i with
  | zero => simp [G_ne prim hu,normalized,P]
  | succ i ih =>
    have ht : 1-(ξ^i*u)^q ≠ 0 := by rw [twist prim]; exact hu
    rw [normalized_succ,mul_pow,←ih,div_pow,pair,←twist prim u i,←ratio prim ht,
      pow_succ',mul_assoc,mul_comm (_ / _),div_mul_div_cancel₀ (G_ne prim ht)]

#print axioms periodic
#print axioms concat
#print axioms ratio
#print axioms ratio_pow
end
end Proofs.Beal.VariableSplitSymbolProduct
