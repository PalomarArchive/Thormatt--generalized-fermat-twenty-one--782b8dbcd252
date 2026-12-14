module

public import Proofs.Beal.VariableSplitFiltrationFrobenius
import Mathlib.Tactic

/-! # Uniform direct comparison at all depths above p

Given x=α/π, the ground-field argument is x^p=A/π^p. The
degree-p carry can simply be added to the transfer value E(x^p).
This yields a strict inequality and permits every isometric test
element, even at depth 2p and when the first radical moves.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationExponential
open Polynomial VariableSplitSymbolProduct VariableSplitSymbolCochain
  VariableSplitFiltrationInertia VariableSplitFiltrationDeep
  VariableSplitFiltrationEstimate VariableSplitFiltrationTransfer
  VariableSplitFiltrationFrobenius
noncomputable section
set_option maxHeartbeats 1300000

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]
  {x π ξ α β γ V D₀ : L} {v : AddValuation L (WithTop ℚ)}

def transport (p : ℕ) (y : L) := (E L p).eval y + carry p y

theorem transport_unit (vp : v (p:L)=((p-1:ℕ):WithTop ℚ)) (hx : 1≤v x) :
    v (transport p x)=0 := by
  have hp := (Fact.out : p.Prime).two_le
  have t := eval_integral (show 0<v (p:L) by rw [vp];norm_cast;omega) hx
  have e := carry_bound vp hx
  apply unit
  rw [transport,add_sub_right_comm]
  exact v.map_lt_add (zero_lt_one.trans_le t)
    (lt_of_lt_of_le (by norm_cast;omega) e)

theorem transport_precise (vp : v (p:L)=((p-1:ℕ):WithTop ℚ)) (hx : 1≤v x) :
    (p:WithTop ℚ)≤v (transport p x-(E L p).eval x) := by
  rw [transport,add_sub_cancel_left]
  exact carry_bound vp hx

theorem W_power (vp : v (p:L)=((p-1:ℕ):WithTop ℚ)) (h : 0<v x) (hx : 1≤v (x^p)) :
    1≤v (((E L p).eval x)^p-1) := by
  have hp := (Fact.out : p.Prime).two_le
  have t := eval_integral (show 0<v (p:L) by rw [vp];norm_cast;omega) hx
  have w := transfer vp h hx
  let b := (E L p).eval x ^ p
  let a := (E L p).eval (x^p)
  rw [show b-1=b-a-(p:L)*x+(a-1)+(p:L)*x by ring]
  apply v.map_le_add (v.map_le_add (le_trans (by norm_cast;omega) w) t)
  rw [v.map_mul,vp]
  exact le_add_of_le_of_nonneg (by norm_cast;omega) h.le

variable [Infinite L]

theorem direct (prim : IsPrimitiveRoot ξ p) (hπ : v π=1)
    (ram : π^(p-1)= -(p:L)) (hz : v (ξ-1)=1) (delta : 2≤v (ξ-1-π))
    (h : 0<v x) (hx : 1≤v (x^p)) :
    (p:WithTop ℚ)<v (G p ξ (π*x) * (E L p).eval x ^p - transport p (x^p)) := by
  have hp := (Fact.out : p.Prime).two_le
  have vp := prime_value hπ ram
  have ha : 1<v (π*x) := by
    rw [v.map_mul,hπ]
    simpa using WithTop.add_lt_add_left (show (1:WithTop ℚ)≠⊤ by simp) h
  have j := approximation prim hπ ram hz delta ha
  rw [←mul_assoc,←pow_succ,show p-2+1=p-1 by omega,ram] at j
  have s := strict_transfer vp h hx
  let B := (E L p).eval x ^ p
  let A := (E L p).eval (x^p)
  let G₀ := G p ξ (π*x)
  have w := W_power vp h hx
  have z : v B=0 := unit (zero_lt_one.trans_le w)
  rw [transport,show G₀*B-(A+carry p (x^p)) =
      (G₀-(1+ -(p:L)*x))*B+(B-A-(p:L)*x-carry p (x^p)) + (p:L)*(1-B)*x by ring]
  apply v.map_lt_add (v.map_lt_add _ s)
  · have wb : 1≤v (1-B) := by rw [v.map_sub_swap];exact w
    rw [v.map_mul,v.map_mul,vp]
    have l : (p:WithTop ℚ) ≤ ((p-1:ℕ):WithTop ℚ)+v (1-B) :=
      le_trans (show (p:WithTop ℚ)≤((p-1:ℕ):WithTop ℚ)+1 by norm_cast;omega)
        (add_le_add_right wb _)
    exact lt_of_lt_of_le (show (p:WithTop ℚ)<(p:WithTop ℚ)+v x by
      simpa using WithTop.add_lt_add_left (show (p:WithTop ℚ)≠⊤ by simp) h)
      (add_le_add_left l _)
  · rw [v.map_mul,z,add_zero]
    exact j

variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ L] {g : Γ} {k : ZMod p}

omit [Infinite L] in
theorem higher (hz : v (ξ-1)=1) (j : ℕ) :
    1≤v (ξ^j-1) := by
  have z := unit (show 0<v (ξ-1) by rw [hz];exact zero_lt_one)
  induction j with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,show ξ^i*ξ-1=(ξ^i-1)*ξ+(ξ-1) by ring]
    apply v.map_le_add _ hz.ge
    rwa [v.map_mul,z,add_zero]

omit [Infinite L] [Fact p.Prime] in
theorem div_pi (hπ : v π=1) (ha : 1<v α) :
    0<v (α/π) := by
  rw [div_eq_mul_inv,v.map_mul,v.map_inv,hπ]
  have t := WithTop.add_lt_add_right (show -(1:WithTop ℚ)≠⊤ by norm_cast) ha
  rwa [show (1:WithTop ℚ)+ -1=0 by norm_cast;norm_num] at t

omit [Infinite L] [Fact p.Prime] in
theorem deep (hπ : v π=1) (h : (p:WithTop ℚ)+1≤v (α^p)) :
    1<v α ∧ 1≤v ((α/π)^p) := by
  have t : π ≠ 0 := v.ne_top_iff.mp (by rw [hπ];simp)
  constructor
  · by_contra! bad
    have r : ∀ i : ℕ, v (α^i)≤(i:WithTop ℚ) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ,Nat.cast_succ,v.map_mul];exact add_le_add ih bad
    have e := h.trans (r p)
    norm_cast at e
    omega
  · rw [show α^p=π^p*(α/π)^p by rw [←mul_pow,mul_div_cancel₀ _ t],v.map_mul,uniform_pow hπ] at h
    exact (WithTop.add_le_add_iff_left (by simp : (p:WithTop ℚ)≠⊤)).mp h

theorem cochain (d : Data p Γ ξ α β γ) (hπ : v π=1)
    (ram : π^(p-1)= -(p:L)) (hz : v (ξ-1)=1) (delta : 2≤v (ξ-1-π))
    (h : (p:WithTop ℚ)+1≤v (α^p)) (hb : Close v β)
    (e : V^p=G p ξ 1) (f : g • V=V) (gp : g • π=π) (iso : Isometric v g)
    (e₀ : D₀^p=transport p (α^p/π^p)) (spec : g • D₀=ξ^k.val*D₀) :
    d.c g=k ∧ d.n g=0 := by
  have hp := (Fact.out : p.Prime).two_le
  have pn : π≠0 := v.ne_top_iff.mp (by rw [hπ];simp)
  have vp := prime_value hπ ram
  obtain ⟨ha,hx⟩ := deep hπ h
  let x := α/π
  have xn : x≠0 := div_ne_zero d.a pn
  have pos := div_pi hπ ha
  have gn : 1≤v ((g • x)/x-1) := by
    have j : g • x=ξ^(d.m g).val*x := by
      let φ := MulSemiringAction.toRingHom Γ L g
      change φ (α/π)=_
      rw [map_div₀,show φ α=_ from d.m_spec g,show φ π=π from gp,mul_div_assoc]
    rw [j,mul_div_cancel_right₀ _ xn]
    exact higher hz _
  have wm := eval_move (p:=p) (show 0<v (p:L) by rw [vp];norm_cast;omega) pos gn xn
  have gb : g • β=β := by
    have a := compare_gt d.prim hz (d.fix g) iso (y:=β) (by
      rw [d.pair,show 1-α^p-1= -(α^p) by ring,v.map_neg]
      exact lt_of_lt_of_le (by norm_cast;omega) h)
    rw [d.n_spec,mul_div_cancel_right₀ _ d.b] at a
    have b : d.n g=0 := separate d.prim hz (by
      rw [ZMod.val_zero,pow_zero,div_one];exact a)
    rw [d.n_spec,b,ZMod.val_zero,pow_zero,one_mul]
  rw [←div_pow] at e₀
  have z : v (D₀^p)=0 := by rw [e₀];exact transport_unit vp hx
  have dn : D₀≠0 := fun q => unit_ne z (by rw [q,zero_pow (NeZero.ne p)])
  apply strict d hz ha hb gb e f wm dn spec iso
  rw [show G p ξ α * (E L p).eval x ^p/D₀^p-1 =
    (G p ξ α * (E L p).eval x ^p-D₀^p)/D₀^p by field_simp [dn],
    div_eq_mul_inv,v.map_mul,v.map_inv,z,neg_zero,add_zero,e₀]
  have a := direct d.prim hπ ram hz delta pos hx
  rwa [mul_div_cancel₀ _ pn] at a

#print axioms direct
#print axioms cochain
end
end Proofs.Beal.VariableSplitFiltrationExponential
