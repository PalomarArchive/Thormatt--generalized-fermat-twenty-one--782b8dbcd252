module

public import Proofs.Beal.VariableSplitSymbolProduct
public import Mathlib.Algebra.Ring.Action.Field
import Mathlib.Tactic

/-! # The cochain of one Steinberg pair

Take q-th roots α and β of A and 1−A, and a q-th root γ of
G(α)/G(1). After removing the normalized prefix from gγ/γ we obtain a
q-th root of unity. Its exponent defines the cochain c. The group acts
on the left, and the discrepancy in c(gt) is −n(g)m(t).
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolCochain
open VariableSplitSymbolProduct
noncomputable section
set_option maxHeartbeats 650000

variable {L : Type*} [Field L]

/-- Root choices in a common field with a group action fixing ξ and A. -/
structure Data (q : ℕ) (Γ : Type*) [Group Γ] [MulSemiringAction Γ L] (ξ α β γ : L) : Prop where
  prim : IsPrimitiveRoot ξ q
  fix : ∀ g : Γ, g • ξ = ξ
  a : α ≠ 0
  b : β ≠ 0
  pair : β^q = 1-α^q
  invariant : ∀ g : Γ, g • (α^q) = α^q
  root : γ^q = G q ξ α / G q ξ 1

variable {q : ℕ} [NeZero q] {ξ α β γ : L}

def digit (prim : IsPrimitiveRoot ξ q) {x : L} (hx : x^q = 1) : ZMod q :=
  (prim.eq_pow_of_pow_eq_one hx).choose

theorem digit_spec (prim : IsPrimitiveRoot ξ q) {x : L} (hx : x^q = 1) :
    x = ξ^(digit prim hx).val := by
  have d := (prim.eq_pow_of_pow_eq_one hx).choose_spec
  rw [digit,ZMod.val_natCast_of_lt d.1,d.2]

theorem unique (prim : IsPrimitiveRoot ξ q) {i j : ZMod q}
    (h : ξ^i.val = ξ^j.val) : i = j :=
  ZMod.val_injective q (prim.pow_inj i.val_lt j.val_lt h)

theorem pow_add_mod (prim : IsPrimitiveRoot ξ q) (i j : ZMod q) :
    ξ^(i+j).val = ξ^i.val * ξ^j.val := by
  rw [ZMod.val_add,←pow_eq_pow_mod _ prim.pow_eq_one,pow_add]

omit [NeZero q] in
theorem pow_mul_mod (prim : IsPrimitiveRoot ξ q) (i j : ZMod q) :
    ξ^(i*j).val = (ξ^i.val)^j.val := by
  rw [ZMod.val_mul,←pow_eq_pow_mod _ prim.pow_eq_one,pow_mul]

variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ L]

private theorem additive {x : L} (prim : IsPrimitiveRoot ξ q) (fix : ∀ g : Γ, g • ξ = ξ)
    (nz : x ≠ 0) {f : Γ → ZMod q} (hf : ∀ g, g • x = ξ^(f g).val * x) (g t : Γ) :
    f (g*t) = f g + f t := by
  apply unique prim
  apply mul_right_cancel₀ nz
  rw [←hf,mul_smul,hf t,smul_mul',smul_pow',fix,hf g,pow_add_mod prim]
  ac_rfl

namespace Data

variable (d : Data q Γ ξ α β γ)

include d

omit [NeZero q] in
theorem m_root (g : Γ) : ((g • α)/α)^q = 1 := by
  rw [div_pow,←smul_pow',d.invariant,div_self (pow_ne_zero q d.a)]

omit [NeZero q] in
theorem n_root (g : Γ) : ((g • β)/β)^q = 1 := by
  rw [div_pow,←smul_pow']
  have inv : g • (β^q) = β^q := by rw [d.pair,smul_sub,smul_one,d.invariant]
  rw [inv,div_self (pow_ne_zero q d.b)]

def m (g : Γ) : ZMod q := digit d.prim (d.m_root g)
def n (g : Γ) : ZMod q := digit d.prim (d.n_root g)

theorem m_spec (g : Γ) : g • α = ξ^(d.m g).val * α :=
  (div_eq_iff d.a).mp (digit_spec d.prim (d.m_root g))

theorem n_spec (g : Γ) : g • β = ξ^(d.n g).val * β :=
  (div_eq_iff d.b).mp (digit_spec d.prim (d.n_root g))

theorem m_mul (g t : Γ) : d.m (g*t) = d.m g + d.m t :=
  additive d.prim d.fix d.a d.m_spec g t

theorem n_mul (g t : Γ) : d.n (g*t) = d.n g + d.n t :=
  additive d.prim d.fix d.b d.n_spec g t

theorem gamma_ne : γ ≠ 0 := by
  have hu : 1-α^q ≠ 0 := d.pair ▸ pow_ne_zero q d.b
  have h : γ^q ≠ 0 := d.root ▸ div_ne_zero (G_ne d.prim hu) (G_one_ne d.prim)
  exact fun e => h (by rw [e,zero_pow (NeZero.ne q)])

theorem c_root (g : Γ) :
    ((g • γ / γ) / normalized ξ α β (d.m g).val)^q = 1 := by
  let f := MulSemiringAction.toRingHom Γ L g
  have fξ : f ξ = ξ := d.fix g
  have fa : f α = ξ^(d.m g).val * α := d.m_spec g
  change ((f γ / γ) / _)^q = 1
  rw [div_pow,div_pow,←map_pow,d.root,map_div₀,map_G,map_G,map_one,fξ,fa,
    div_div_div_cancel_right₀ (G_one_ne d.prim),ratio_pow d.prim d.pair d.b,
    div_self (pow_ne_zero _ (normalized_ne d.prim d.pair d.b _))]

def c (g : Γ) : ZMod q := digit d.prim (d.c_root g)

theorem c_spec (g : Γ) : (g • γ) / γ = ξ^(d.c g).val * normalized ξ α β (d.m g).val :=
  (div_eq_iff (normalized_ne d.prim d.pair d.b _)).mp (digit_spec d.prim (d.c_root g))

theorem c_action (g : Γ) : g • γ = ξ^(d.c g).val * normalized ξ α β (d.m g).val * γ :=
  (div_eq_iff d.gamma_ne).mp (d.c_spec g)

theorem normalized_action (g : Γ) (i : ZMod q) :
    ξ^(d.n g * i).val * (g • normalized ξ α β i.val) =
      normalized ξ (ξ^(d.m g).val * α) β i.val := by
  let f := MulSemiringAction.toRingHom Γ L g
  have fξ : f ξ = ξ := d.fix g
  have fa : f α = ξ^(d.m g).val * α := d.m_spec g
  have fb : f β = ξ^(d.n g).val * β := d.n_spec g
  change _ * f _ = _
  rw [map_normalized,fξ,fa,fb,normalized_scale,pow_mul_mod d.prim,
    mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ (d.prim.ne_zero (NeZero.ne q))))]

/-- Concatenation after acting on the second prefix. -/
theorem concatenate (g t : Γ) :
    normalized ξ α β (d.m (g*t)).val = normalized ξ α β (d.m g).val *
      (ξ^(d.n g * d.m t).val * (g • normalized ξ α β (d.m t).val)) := by
  rw [d.normalized_action,d.m_mul,concat d.prim d.pair d.b]

theorem c_mul (g t : Γ) : d.c (g*t) - d.c g - d.c t = -(d.n g) * d.m t := by
  suffices e : d.c (g*t) + d.n g * d.m t = d.c g + d.c t by
    rw [neg_mul,sub_sub,←e]
    abel
  apply unique d.prim
  rw [pow_add_mod d.prim,pow_add_mod d.prim]
  apply mul_right_cancel₀ (normalized_ne d.prim d.pair d.b (d.m (g*t)).val)
  have e : ξ^(d.c (g*t)).val * normalized ξ α β (d.m (g*t)).val =
      ξ^(d.c t).val * (g • normalized ξ α β (d.m t).val) *
        (ξ^(d.c g).val * normalized ξ α β (d.m g).val) := by
    rw [←d.c_spec,←d.c_spec,mul_smul,d.c_action t,smul_mul',smul_mul',smul_pow',d.fix,
      mul_div_assoc]
  rw [mul_right_comm (ξ^(d.c (g*t)).val),e,d.concatenate]
  ac_rfl

/-- Replacing γ by another root of the same ratio has no effect. -/
theorem c_independent {γ' : L} (other : Data q Γ ξ α β γ') (g : Γ) :
    d.c g = other.c g := by
  have ht : (γ'/γ)^q = 1 := by
    rw [div_pow,other.root,←d.root,div_self (pow_ne_zero q d.gamma_ne)]
  obtain ⟨i,_,hi⟩ := d.prim.eq_pow_of_pow_eq_one ht
  have he : γ' = ξ^i * γ := (div_eq_iff d.gamma_ne).mp hi.symm
  have eq : (g • γ')/γ' = (g • γ)/γ := by
    rw [he,smul_mul',smul_pow',d.fix,
      mul_div_mul_left _ _ (pow_ne_zero i (d.prim.ne_zero (NeZero.ne q)))]
  apply unique d.prim
  apply mul_right_cancel₀ (normalized_ne d.prim d.pair d.b (d.m g).val)
  rw [←d.c_spec,←eq]
  exact other.c_spec g

end Data

#print axioms Data.m_mul
#print axioms Data.n_mul
#print axioms Data.c_spec
#print axioms Data.c_mul
#print axioms Data.c_independent
end
end Proofs.Beal.VariableSplitSymbolCochain
