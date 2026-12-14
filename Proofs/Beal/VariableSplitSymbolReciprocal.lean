module

public import Proofs.Beal.VariableSplitSymbolInversion
public import Proofs.Beal.VariableSplitCocycle
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Reciprocity in the argument of the Steinberg cochain

For A replaced by 1/A take α' = 1/α and β' = −β/α. Comparing
the new products with those for the inverse generator gives
c' + c = −m²/2. The two alternating cochains therefore cancel.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolReciprocal
open Finset VariableSplitSymbolProduct VariableSplitSymbolCochain
open VariableSplitSymbolInversion (inverted invert_m invert_c)
open VariableSplitCocycle (alternating)
noncomputable section
set_option maxHeartbeats 850000

variable {L : Type*} [Field L] {ξ α β γ γ₀ γ' : L} {q r : ℕ}

def triangle (n : ℕ) := ∑ i ∈ range n, i

private theorem triangle_half (hr : q = 2*r+1) : triangle q = r*q := by
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  rw [triangle,sum_range_id_mul_two,show q-1 = 2*r by omega]
  ring

private theorem triangle_mod [NeZero q] (i : ZMod q) :
    (triangle i.val : ZMod q)*2 + i = i*i := by
  have h (n : ℕ) : triangle n * 2 + n = n*n := by
    rw [triangle,sum_range_id_mul_two]
    cases n with
    | zero => rfl
    | succ n => rw [Nat.succ_sub_one]; ring
  have e := congrArg (fun n : ℕ => (n:ZMod q)) (h i.val)
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val] using e

/-- Compare the weighted products before and after reversing the argument.
The factor from ξ alone cancels by comparison with the value at 1. -/
theorem weighted (q : ℕ) (hξ : ξ ≠ 0) (ha : α ≠ 0) :
    G q ξ α⁻¹ * α^(triangle q) * G q ξ⁻¹ 1 = G q ξ 1 * G q ξ⁻¹ α := by
  unfold G triangle
  rw [←Finset.prod_pow_eq_pow_sum,←prod_mul_distrib,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [←mul_pow,←mul_pow,←mul_pow,inv_pow]
  congr 1
  have nz := pow_ne_zero i hξ
  field_simp
  ring

theorem reciprocal_prefix (hξ : ξ ≠ 0) (ha : α ≠ 0) (β : L) (n : ℕ) :
    normalized ξ α⁻¹ (-β/α) n = ξ^(triangle n) * normalized ξ⁻¹ α β n := by
  induction n with
  | zero => simp [normalized,P,triangle]
  | succ n ih =>
    have one : (1-ξ^n*α⁻¹)/(-β/α) = ξ^n*((1-ξ⁻¹^n*α)/β) := by
      rw [inv_pow]
      by_cases hb : β = 0
      · simp [hb]
      have nz := pow_ne_zero n hξ
      field_simp
      ring
    rw [normalized_succ,normalized_succ,ih,one,show triangle (n+1) = triangle n+n from
      sum_range_succ (fun i => i) n,pow_add]
    ac_rfl

variable [NeZero q] {Γ : Type*} [Group Γ] [MulSemiringAction Γ L]
variable (d : Data q Γ ξ α β γ)
include d

theorem reciprocal_data (e : Data q Γ ξ⁻¹ α β γ₀) (hr : q = 2*r+1) :
    Data q Γ ξ α⁻¹ (-β/α) (γ₀ / α^r) where
  prim := d.prim
  fix := d.fix
  a := inv_ne_zero d.a
  b := div_ne_zero (neg_ne_zero.mpr d.b) d.a
  pair := by
    rw [div_pow,(show Odd q from ⟨r,hr⟩).neg_pow,d.pair,inv_pow]
    have ha := d.a
    field_simp
    ring
  invariant g := by rw [inv_pow,smul_inv'',d.invariant]
  root := by
    have h₁ := G_one_ne d.prim
    have h₂ := G_one_ne d.prim.inv
    have h := weighted q (d.prim.ne_zero (NeZero.ne q)) d.a
    rw [triangle_half hr] at h
    rw [div_pow,e.root,←pow_mul]
    rw [div_eq_div_iff (pow_ne_zero _ d.a) h₁,div_mul_eq_mul_div,div_eq_iff h₂,
      mul_comm (G q ξ⁻¹ α)]
    exact h.symm

variable (other : Data q Γ ξ α⁻¹ (-β/α) γ')

theorem reciprocal_m (g : Γ) : other.m g = -d.m g := by
  rw [←add_eq_zero_iff_eq_neg]
  apply unique d.prim
  rw [pow_add_mod d.prim,ZMod.val_zero,pow_zero]
  have e : α⁻¹ * α = 1 := inv_mul_cancel₀ d.a
  have h := congrArg (fun x => g • x) e
  rw [smul_mul',other.m_spec,d.m_spec,smul_one,mul_mul_mul_comm,e,mul_one] at h
  exact h

theorem reciprocal_n (g : Γ) : other.n g = d.n g - d.m g := by
  rw [eq_sub_iff_add_eq]
  apply unique d.prim
  rw [pow_add_mod d.prim]
  have e : (-β/α)*α = -β := div_mul_cancel₀ _ d.a
  have h := congrArg (fun x => g • x) e
  rw [smul_mul',other.n_spec,d.m_spec,smul_neg,d.n_spec,mul_mul_mul_comm,e,←mul_neg] at h
  exact mul_right_cancel₀ (neg_ne_zero.mpr d.b) h

private theorem exp_eq (e : Data q Γ ξ⁻¹ α β γ₀)
    (u : Data q Γ ξ α⁻¹ (-β/α) (γ₀ / α^r)) (g : Γ) :
    u.c g + triangle (-d.m g).val + d.m g*r + d.c g = 0 := by
  have he := congrArg (fun x : L => g • x)
    (div_mul_cancel₀ γ₀ (pow_ne_zero r d.a))
  rw [smul_mul',u.c_action,smul_pow',d.m_spec,e.c_action,reciprocal_m d u,
    invert_m d e,invert_c d e,reciprocal_prefix (d.prim.ne_zero (NeZero.ne q)) d.a,
    mul_pow,inv_pow] at he
  let N := normalized ξ⁻¹ α β (-d.m g).val
  have hn : N ≠ 0 := normalized_ne e.prim e.pair e.b _
  have eq : ξ^(u.c g).val * ξ^(triangle (-d.m g).val) * (ξ^(d.m g).val)^r =
      (ξ^(d.c g).val)⁻¹ := by
    apply mul_right_cancel₀ (mul_ne_zero hn e.gamma_ne)
    calc
      _ = ξ^(u.c g).val * (ξ^(triangle (-d.m g).val) * N) *
          ((γ₀ / α^r) * α^r) * (ξ^(d.m g).val)^r := by
        rw [div_mul_cancel₀ _ (pow_ne_zero r d.a)]
        ac_rfl
      _ = _ := by
        rw [←mul_assoc, mul_right_comm _ (α^r), mul_assoc _ ((ξ^(d.m g).val)^r),←mul_assoc _ N γ₀]
        exact he
  apply unique d.prim
  rw [pow_add_mod d.prim,pow_add_mod d.prim,pow_add_mod d.prim,pow_mul_mod d.prim,
    ZMod.val_natCast,ZMod.val_natCast,←pow_eq_pow_mod _ d.prim.pow_eq_one,
    ←pow_eq_pow_mod _ (show (ξ^(d.m g).val)^q = 1 by
      rw [pow_right_comm,d.prim.pow_eq_one,one_pow]),eq,inv_mul_cancel₀
      (pow_ne_zero _ (d.prim.ne_zero (NeZero.ne q))),ZMod.val_zero,pow_zero]

variable [Fact q.Prime] [NeZero (2 : ZMod q)]

theorem reciprocal (odd : Odd q) (g : Γ) :
    alternating other.c other.m other.n g = -alternating d.c d.m d.n g := by
  obtain ⟨r,hr⟩ := odd
  have u := reciprocal_data d (inverted d) hr
  have e := exp_eq d (inverted d) u g
  have ht := triangle_mod (-d.m g)
  have hr' : 2*(r:ZMod q)+1 = 0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,ZMod.natCast_self]
      using congrArg (fun n : ℕ => (n : ZMod q)) hr.symm
  rw [←other.c_independent u] at e
  rw [alternating,alternating,reciprocal_n d other,reciprocal_m d other]
  have nz := NeZero.ne (2 : ZMod q)
  apply mul_right_cancel₀ nz
  rw [add_mul,div_mul_cancel₀ _ nz,neg_mul _ (2:ZMod q),add_mul,div_mul_cancel₀ _ nz]
  linear_combination 2 * e - ht - d.m g * hr'

#print axioms weighted
#print axioms reciprocal_prefix
#print axioms reciprocal_data
#print axioms reciprocal_m
#print axioms reciprocal_n
#print axioms reciprocal
end
end Proofs.Beal.VariableSplitSymbolReciprocal
