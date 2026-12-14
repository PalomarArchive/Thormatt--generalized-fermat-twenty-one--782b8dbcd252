module

public import Proofs.Beal.VariableSplitSymbolProduct
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! # Changing the primitive root in the two cyclic products

Reindexing by multiplication by k introduces a correction product H,
whose exponents are the quotients of kj by q. Incrementing j introduces
one carry exactly when the new residue is below k. These residues supply
the prefix of length k, giving an identity without extracting roots.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolReindex
open Finset VariableSplitSymbolProduct
noncomputable section
set_option maxHeartbeats 750000

variable {L : Type*} [Field L] {q k : ℕ}

def H (q k : ℕ) (ξ u : L) :=
  ∏ j ∈ range q, (1 - ξ^(k*j)*u)^(k*j/q)

theorem map_H {K : Type*} [Field K] (f : L →+* K) (q k : ℕ) (ξ u : L) :
    f (H q k ξ u) = H q k (f ξ) (f u) := by
  simp only [H,map_prod,map_pow,map_sub,map_one,map_mul]

private theorem carry (hk : k < q) (j : ℕ) :
    k*(j+1)/q = k*j/q + (if k*(j+1)%q < k then 1 else 0) := by
  have pos : 0 < q := by omega
  have lt := Nat.mod_lt (k*j) pos
  rw [Nat.mul_succ,Nat.add_div pos,Nat.add_mod_eq_ite,Nat.div_eq_of_lt hk,Nat.mod_eq_of_lt hk]
  split_ifs <;> omega

variable [NeZero q]

private theorem permute (hk : k.Coprime q) (a : ℕ) (f : ℕ → L) :
    (∏ j ∈ range q, f (k*(j+a)%q)) = ∏ j ∈ range q, f j := by
  let b (j : ℕ) := k*(j+a)%q
  have inj : Set.InjOn b (range q) := by
    intro i hi j hj h
    have e : i ≡ j [MOD q] :=
      Nat.ModEq.add_right_cancel' a (Nat.ModEq.cancel_left_of_coprime hk.symm h)
    exact (Nat.mod_eq_of_lt (mem_range.mp hi)).symm.trans
      ((show i%q = j%q from e).trans (Nat.mod_eq_of_lt (mem_range.mp hj)))
  have all : (range q).image b = range q := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.mod_lt _ (NeZero.pos q))
    · exact (card_image_of_injOn inj).ge
  exact (prod_image inj (f := f)).symm.trans (congrArg (fun s => ∏ j ∈ s, f j) all)

variable {ξ : L} (prim : IsPrimitiveRoot ξ q) (hk : k.Coprime q)
include prim hk

/-- The weighted products differ by a q-th power. -/
theorem reindex_G (u : L) :
    G q (ξ^k) u ^ k = G q ξ u * H q k ξ u ^ q := by
  have re := permute hk 0 (fun j => (1-ξ^j*u)^j)
  unfold G H
  rw [←re,←prod_pow,←prod_pow,←prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [Nat.add_zero,←pow_eq_pow_mod (k*j) prim.pow_eq_one,←pow_mul ξ,←pow_mul,←pow_mul,
    ←pow_add,mul_comm j k,mul_comm (k*j/q),Nat.mod_add_div]

theorem H_ne (u : L) (hu : G q (ξ^k) u ≠ 0) : H q k ξ u ≠ 0 := by
  intro e
  have eq := reindex_G prim hk u
  rw [e,zero_pow (NeZero.ne q),mul_zero] at eq
  exact pow_ne_zero k hu eq

variable (lt : k < q)
include lt

private theorem carries (u : L) :
    (∏ j ∈ range q, (1-ξ^(k*(j+1))*u)^(if k*(j+1)%q < k then 1 else 0)) = P ξ u k := by
  let f (i : ℕ) := if i < k then 1-ξ^i*u else 1
  calc
    _ = ∏ j ∈ range q, f (k*(j+1)%q) := by
      apply prod_congr rfl
      intro j _
      unfold f
      rw [←pow_eq_pow_mod (k*(j+1)) prim.pow_eq_one]
      split <;> simp
    _ = ∏ j ∈ range q, f j := permute hk 1 f
    _ = _ := by
      have e : (range q).filter (fun j => j < k) = range k := by
        ext j
        simp only [mem_filter,mem_range]
        omega
      unfold f
      rw [←prod_filter,e,P]

/-- Shifting the argument by ξ^k produces one prefix of length k. -/
theorem shift_H (u : L) :
    H q k ξ (ξ^k*u) * P ξ u k = H q k ξ u * (1-u)^k := by
  let f (j : ℕ) := (1-ξ^(k*j)*u)^(k*j/q)
  calc
    _ = ∏ j ∈ range q, f (j+1) := by
      rw [←carries prim hk lt,H,←prod_mul_distrib]
      apply prod_congr rfl
      intro j _
      unfold f
      rw [carry lt,pow_add,Nat.mul_succ,pow_add,mul_assoc]
    _ = ∏ j ∈ range (q+1), f j := by
      rw [prod_range_succ',show f 0 = 1 by simp [f],mul_one]
    _ = _ := by
      have e : f q = (1-u)^k := by
        rw [show f q = (1-ξ^(k*q)*u)^(k*q/q) from rfl,
          Nat.mul_div_cancel _ (NeZero.pos q),mul_comm k q,pow_mul,prim.pow_eq_one,one_pow,one_mul]
      rw [prod_range_succ,e]
      rfl

theorem reindex_P (u : L) (n : ℕ) :
    P (ξ^k) u n ^ k * H q k ξ u = P ξ u (k*n) * H q k ξ ((ξ^k)^n*u) := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [show P (ξ^k) u (n+1) = P (ξ^k) u n * (1-(ξ^k)^n*u) by rw [P,P,prod_range_succ],
      mul_pow,mul_right_comm,ih,Nat.mul_succ,P_add,pow_mul ξ k n,pow_succ' (ξ^k),
      mul_assoc (ξ^k),mul_assoc,←shift_H prim hk lt,mul_comm (H _ _ _ _),←mul_assoc]

theorem reindex_normalized (u β : L) (n : ℕ) :
    normalized (ξ^k) u β n ^ k * H q k ξ u =
      normalized ξ u β (k*n) * H q k ξ ((ξ^k)^n*u) := by
  rw [normalized,normalized,div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,
    reindex_P prim hk lt,←pow_mul β,mul_comm n k]

#print axioms reindex_G
#print axioms shift_H
#print axioms reindex_P
#print axioms reindex_normalized
end
end Proofs.Beal.VariableSplitSymbolReindex
