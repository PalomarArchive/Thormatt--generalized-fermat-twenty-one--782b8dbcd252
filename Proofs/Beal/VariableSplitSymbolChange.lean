module

public import Proofs.Beal.VariableSplitSymbolCochain
import Mathlib.Tactic

/-! # Changing the two roots in a Steinberg pair

Multiplying α and β by ξʳ and ξˢ preserves the two Kummer characters.
The cochain changes by s m − r n, independently of the chosen γ.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolChange
open VariableSplitSymbolProduct VariableSplitSymbolCochain
noncomputable section
set_option maxHeartbeats 650000

variable {q : ℕ} [NeZero q] {L : Type*} [Field L] {Γ : Type*} [Group Γ]
  [MulSemiringAction Γ L] {ξ α β γ γ' : L}

variable (d : Data q Γ ξ α β γ) (r s : ZMod q)

include d

/-- A compatible translated choice of all three roots. -/
theorem changed :
    Data q Γ ξ (ξ^r.val*α) (ξ^s.val*β) (γ * normalized ξ α β r.val) where
  prim := d.prim
  fix := d.fix
  a := mul_ne_zero (pow_ne_zero _ (d.prim.ne_zero (NeZero.ne q))) d.a
  b := mul_ne_zero (pow_ne_zero _ (d.prim.ne_zero (NeZero.ne q))) d.b
  pair := by rw [twist d.prim,twist d.prim,d.pair]
  invariant g := by rw [twist d.prim,d.invariant]
  root := by
    have hu : 1-α^q ≠ 0 := d.pair ▸ pow_ne_zero q d.b
    rw [mul_pow,d.root,←ratio_pow d.prim d.pair d.b,mul_comm,
      div_mul_div_cancel₀ (G_ne d.prim hu)]

private theorem unchanged {x : L} (nx : x ≠ 0) {i j a : ZMod q} (g : Γ)
    (hi : g • x = ξ^i.val * x)
    (hj : g • (ξ^a.val*x) = ξ^j.val * (ξ^a.val*x)) : j = i := by
  apply unique d.prim
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero a.val (d.prim.ne_zero (NeZero.ne q))) nx)
  rw [←hj,smul_mul',smul_pow',d.fix,hi,mul_left_comm]

variable (other : Data q Γ ξ (ξ^r.val*α) (ξ^s.val*β) γ')

theorem change_m (g : Γ) : other.m g = d.m g :=
  unchanged d d.a g (d.m_spec g) (other.m_spec g)

theorem change_n (g : Γ) : other.n g = d.n g :=
  unchanged d d.b g (d.n_spec g) (other.n_spec g)

/-- Compare the two paths of lengths m then r, and r then m. -/
private theorem interchange (g : Γ) :
    normalized ξ α β (d.m g).val *
        (ξ^(d.n g*r).val * (g • normalized ξ α β r.val)) =
      normalized ξ α β r.val * (ξ^(s*d.m g).val *
        normalized ξ (ξ^r.val*α) (ξ^s.val*β) (d.m g).val) := by
  rw [d.normalized_action,←concat d.prim d.pair d.b,add_comm,concat d.prim d.pair d.b,
    normalized_scale,pow_mul_mod d.prim,mul_div_cancel₀ _
      (pow_ne_zero _ (pow_ne_zero _ (d.prim.ne_zero (NeZero.ne q))))]

theorem change_c (g : Γ) : other.c g = d.c g + s*d.m g - r*d.n g := by
  let e := changed d r s
  rw [other.c_independent e,eq_sub_iff_add_eq,mul_comm r]
  apply unique d.prim
  rw [pow_add_mod d.prim,pow_add_mod d.prim]
  let N := normalized ξ (ξ^r.val*α) (ξ^s.val*β) (d.m g).val
  let y := γ * normalized ξ α β r.val
  have hN : N ≠ 0 := normalized_ne e.prim e.pair e.b _
  have hact : g • y = ξ^(e.c g).val * N * y := by
    rw [e.c_action,change_m d r s e]
  apply mul_right_cancel₀ (mul_ne_zero hN e.gamma_ne)
  calc
    _ = ξ^(d.n g*r).val * (ξ^(e.c g).val * N * y) := by unfold y; ac_rfl
    _ = ξ^(d.c g).val * γ * (normalized ξ α β (d.m g).val *
        (ξ^(d.n g*r).val * (g • normalized ξ α β r.val))) := by
      rw [←hact]; unfold y; rw [smul_mul',d.c_action]
      ac_rfl
    _ = _ := by rw [interchange d r s]; unfold N; ac_rfl

#print axioms changed
#print axioms change_m
#print axioms change_n
#print axioms change_c
end
end Proofs.Beal.VariableSplitSymbolChange
