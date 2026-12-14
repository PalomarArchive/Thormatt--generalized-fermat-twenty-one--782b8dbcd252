module

public import Proofs.Beal.VariableSplitSymbolCochain
import Mathlib.Tactic

/-! # Invariance of the Steinberg cochain under inversion of ξ

Reversing the nonzero indices pairs the weights i and q−i. The same
reversal of a normalized prefix contributes its two endpoint factors.
Together they negate the Kummer exponents while preserving the cochain.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolInversion
open Finset VariableSplitSymbolProduct VariableSplitSymbolCochain
noncomputable section
set_option maxHeartbeats 700000

variable {L : Type*} [Field L]

/-- All factors except the term at the identity. -/
def D (q : ℕ) (ξ u : L) := ∏ i ∈ (range q).erase 0, (1-ξ^i*u)

variable {q : ℕ} [NeZero q] {ξ α β γ γ' : L}

/-- Multiply by the missing factor to recover the complete cycle. -/
theorem D_mul (prim : IsPrimitiveRoot ξ q) (u : L) : D q ξ u * (1-u) = 1-u^q := by
  have h := prod_erase_mul (range q) (fun i => 1-ξ^i*u) (mem_range.mpr (NeZero.pos q))
  simpa only [D,pow_zero,one_mul] using h.trans (cycle prim u)

omit [NeZero q] in
theorem D_one_ne (prim : IsPrimitiveRoot ξ q) : D q ξ 1 ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  obtain ⟨nz,h⟩ := mem_erase.mp hi
  rw [mul_one]
  exact sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt nz (mem_range.mp h)).symm

private theorem G_erase (ξ u : L) :
    G q ξ u = ∏ i ∈ (range q).erase 0, (1-ξ^i*u)^i := by
  have e := prod_erase_mul (range q) (fun i => (1-ξ^i*u)^i) (mem_range.mpr (NeZero.pos q))
  simpa only [G,pow_zero,mul_one] using e.symm

theorem reverse_G (prim : IsPrimitiveRoot ξ q) (u : L) :
    G q ξ⁻¹ u * G q ξ u = D q ξ u ^ q := by
  have rev (i : ℕ) (hi : i ∈ (range q).erase 0) : q-i ∈ (range q).erase 0 := by
    simp only [mem_erase,mem_range] at hi ⊢
    omega
  have reindex : G q ξ⁻¹ u = ∏ i ∈ (range q).erase 0, (1-ξ^i*u)^(q-i) := by
    rw [G_erase]
    apply prod_bij (fun i _ => q-i) rev
    · intro i hi j hj he
      simp only [mem_erase,mem_range] at hi hj
      omega
    · intro i hi
      exact ⟨q-i,rev i hi,Nat.sub_sub_self (mem_range.mp (mem_erase.mp hi).2).le⟩
    · intro i hi
      have le := (mem_range.mp (mem_erase.mp hi).2).le
      have inv : ξ⁻¹ ^ i = ξ^(q-i) := by
        rw [inv_pow,←mul_eq_one_iff_inv_eq₀ (pow_ne_zero i (prim.ne_zero (NeZero.ne q))),
          ←pow_add,Nat.add_sub_of_le le,prim.pow_eq_one]
      rw [inv,Nat.sub_sub_self le]
  rw [reindex,G_erase,D,←prod_mul_distrib,←prod_pow]
  apply prod_congr rfl
  intro i hi
  rw [←pow_add,Nat.sub_add_cancel (mem_range.mp (mem_erase.mp hi).2).le]

theorem pow_inv (prim : IsPrimitiveRoot ξ q) (i : ZMod q) :
    ξ⁻¹ ^ (-i).val = ξ^i.val := by
  rw [inv_pow,←mul_eq_one_iff_inv_eq₀ (pow_ne_zero _ (prim.ne_zero (NeZero.ne q))),
    ←pow_add_mod prim,neg_add_cancel,ZMod.val_zero,pow_zero]

private theorem step (prim : IsPrimitiveRoot ξ q) (pair : β^q = 1-α^q) (hb : β ≠ 0)
    (i : ZMod q) : normalized ξ α β (i+1).val =
      normalized ξ α β i.val * ((1-ξ^i.val*α)/β) := by
  have e : i+1 = (↑(i.val+1) : ZMod q) := by simp
  rw [e,ZMod.val_natCast,(periodic prim pair hb).map_mod_nat,normalized_succ]

/-- Cyclic reversal of a prefix, valid also at zero and across the carry. -/
theorem reverse_prefix (prim : IsPrimitiveRoot ξ q) (pair : β^q = 1-α^q)
    (hb : β ≠ 0) (i : ZMod q) :
    normalized ξ⁻¹ α β (-i).val * normalized ξ α β i.val * (1-ξ^i.val*α) = 1-α := by
  suffices ∀ n : ℕ, let j := (n:ZMod q)
      normalized ξ⁻¹ α β (-j).val * normalized ξ α β j.val * (1-ξ^j.val*α) = 1-α by
    simpa only [ZMod.natCast_zmod_val] using this i.val
  intro n
  induction n with
  | zero => simp [normalized,P]
  | succ n ih =>
    let j := (n:ZMod q)
    have rev : normalized ξ⁻¹ α β (-j).val = normalized ξ⁻¹ α β (-(j+1)).val *
        ((1-ξ^(j+1).val*α)/β) := by
      have h := step prim.inv pair hb (-(j+1))
      rw [show -(j+1)+1 = -j by abel,pow_inv prim] at h
      exact h
    simp only [Nat.cast_succ]
    rw [step prim pair hb]
    change normalized ξ⁻¹ α β (-j).val * normalized ξ α β j.val * (1-ξ^j.val*α) = 1-α at ih
    rw [rev] at ih
    rw [←ih]
    simp only [div_eq_mul_inv]
    ac_rfl

variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ L]
variable (d : Data q Γ ξ α β γ)
include d

theorem inverted :
    Data q Γ ξ⁻¹ α β (D q ξ α / (γ * D q ξ 1)) where
  prim := d.prim.inv
  fix g := by rw [smul_inv'',d.fix]
  a := d.a
  b := d.b
  pair := d.pair
  invariant := d.invariant
  root := by
    have h := G_ne d.prim (show 1-α^q ≠ 0 from d.pair ▸ pow_ne_zero q d.b)
    have h1 := G_one_ne d.prim
    have h2 := G_one_ne d.prim.inv
    rw [div_pow,mul_pow,←reverse_G d.prim,←reverse_G d.prim,d.root]
    field_simp

variable (other : Data q Γ ξ⁻¹ α β γ')

theorem invert_m (g : Γ) : other.m g = -d.m g := by
  apply unique d.prim.inv
  rw [pow_inv d.prim]
  apply mul_right_cancel₀ d.a
  rw [←other.m_spec,←d.m_spec]

theorem invert_n (g : Γ) : other.n g = -d.n g := by
  apply unique d.prim.inv
  rw [pow_inv d.prim]
  apply mul_right_cancel₀ d.b
  rw [←other.n_spec,←d.n_spec]

theorem invert_c (g : Γ) : other.c g = d.c g := by
  let e := inverted d
  let y := D q ξ α / (γ * D q ξ 1)
  have fixed : g • D q ξ 1 = D q ξ 1 := by
    let f := MulSemiringAction.toRingHom Γ L g
    have h : f ξ = ξ := d.fix g
    change f _ = _
    simp only [D,map_prod,map_sub,map_pow,map_mul,map_one,h]
  have eq : y * (γ * D q ξ 1) * (1-α) = β^q := by
    unfold y
    rw [div_mul_cancel₀ _ (mul_ne_zero d.gamma_ne (D_one_ne d.prim)),D_mul d.prim,d.pair]
  have move := congrArg (fun x : L => g • x) eq
  have hb : g • (β^q) = β^q := by rw [d.pair,smul_sub,smul_one,d.invariant]
  rw [hb,smul_mul',smul_mul',smul_mul',fixed,smul_sub,smul_one,d.m_spec,
    e.c_action,d.c_action,invert_m d e] at move
  rw [other.c_independent e]
  apply unique d.prim
  rw [←inv_inv (ξ^(e.c g).val),←mul_eq_one_iff_inv_eq₀ (inv_ne_zero (pow_ne_zero _ (d.prim.ne_zero (NeZero.ne q)))),←inv_pow]
  apply mul_right_cancel₀ (pow_ne_zero q d.b)
  rw [one_mul]
  calc
    _ = (ξ⁻¹ ^ (e.c g).val * ξ^(d.c g).val) * (y * (γ * D q ξ 1)) *
        (normalized ξ⁻¹ α β (-(d.m g)).val * normalized ξ α β (d.m g).val *
          (1-ξ^(d.m g).val*α)) := by
      rw [reverse_prefix d.prim d.pair d.b,mul_assoc _ (y * (γ * D q ξ 1)) _,eq]
    _ = _ := by rw [←move]; unfold y; ac_rfl

#print axioms reverse_G
#print axioms reverse_prefix
#print axioms inverted
#print axioms invert_m
#print axioms invert_n
#print axioms invert_c
end
end Proofs.Beal.VariableSplitSymbolInversion
