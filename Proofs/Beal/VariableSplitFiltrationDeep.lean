module

public import Proofs.Beal.VariableSplitFiltrationInertia
import Mathlib.Tactic

/-! # Direct evaluation of the cochain on deep arguments

The assumptions on G and W below are finite coefficient bounds. The
comparison permits either a ground-field residue correction or an
inertial test element. In both cases the action can move the first
Kummer radical.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationDeep
open VariableSplitSymbolProduct VariableSplitSymbolCochain VariableSplitFiltrationInertia
noncomputable section
set_option maxHeartbeats 1000000

variable {L : Type*} [Field L] {p : ℕ} {x y z ξ α β γ V W D₀ U₀ : L}
    {v : AddValuation L (WithTop ℚ)} {Γ : Type*} [Group Γ] [MulSemiringAction Γ L]
    {g : Γ} {k : ZMod p}

/-- The cancellation through valuation p, including the carry at p. -/
theorem cancel (hp : 2≤p) (hz : ((p-1:ℕ):WithTop ℚ)≤v z)
    (hx : (p:WithTop ℚ)≤v (x-(1+z))) (hy : (p:WithTop ℚ)≤v (y-(1-z))) :
    (p:WithTop ℚ)≤v (x*y-1) := by
  have t : 0 ≤ v z := le_trans (by simp) hz
  have m := v.map_le_add (show 0≤v 1 by simp) t
  have e : 0 ≤ v y := by
    have h := v.map_le_add (le_trans (show (0:WithTop ℚ)≤p by simp) hy)
      (v.map_le_sub (show 0≤v 1 by simp) t)
    rwa [sub_add_cancel] at h
  rw [show x*y-1=(x-(1+z))*y+(1+z)*(y-(1-z))-z*z by ring]
  apply v.map_le_sub
  · apply v.map_le_add
    · rw [v.map_mul]; exact le_add_of_le_of_nonneg hx e
    · rw [v.map_mul]; exact le_add_of_nonneg_of_le m hy
  · rw [v.map_mul]
    apply le_trans _ (add_le_add hz hz)
    norm_cast
    omega

/-- The constant term is fixed and every positive-degree monomial
in the transfer polynomial changes by more than one valuation unit. -/
theorem poly_move (t : L) (ht : 0<v t) (gt : 1≤v ((g • t)/t-1)) (tn : t≠0)
    {ι : Type*} (s : Finset ι) (a : ι → L) (d : ι → ℕ)
    (ha : ∀ i∈s, 0≤v (a i)) (fix : ∀ i∈s, g • a i=a i) (hd : ∀ i∈s, 0<d i) :
    Close v ((g • (1+∑ i ∈ s, a i*t^(d i)))/(1+∑ i ∈ s, a i*t^(d i))) := by
  let u := (g • t)/t
  have un : v u=0 := unit (zero_lt_one.trans_le gt)
  have pw : ∀ n : ℕ, 1≤v (u^n-1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,show u^n*u-1=(u^n-1)*u+(u-1) by ring]
      apply v.map_le_add _ gt
      rwa [v.map_mul,un,add_zero]
  have term : ∀ i∈s, 0<v (a i*t^(d i)) := by
    intro i hi
    rw [v.map_mul,v.map_pow]
    have h : 0 < d i • v t := nsmul_pos ht (hd _ hi).ne'
    exact lt_of_lt_of_le h (le_add_of_nonneg_left (ha i hi))
  apply close_div
  · rw [smul_add,smul_one,Finset.smul_sum,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
    apply v.map_lt_sum (by simp)
    intro i hi
    rw [smul_mul',fix i hi,smul_pow',show g • t=u*t from (div_mul_cancel₀ _ tn).symm,
      mul_pow,show a i*(u^d i*t^d i)-a i*t^d i=(u^d i-1)*(a i*t^d i) by ring,v.map_mul]
    have r := term i hi
    exact lt_of_lt_of_le (show 1<1+v (a i*t^d i) by
      simpa using WithTop.add_lt_add_left (show (1:WithTop ℚ)≠⊤ by simp) r)
      (add_le_add_left (pw _) _)
  · apply unit
    rw [add_sub_cancel_left]
    exact v.map_lt_sum (by simp) term

variable [Fact p.Prime]

theorem strict (d : Data p Γ ξ α β γ) (hz : v (ξ-1)=1)
    (ha : 1<v α) (hb : Close v β) (fixed : g • β=β)
    (e : V^p=G p ξ 1) (f : g • V=V) (w : Close v ((g • W)/W))
    (d0 : D₀≠0) (spec : g • D₀=ξ^k.val*D₀) (iso : Isometric v g)
    (bound : (p:WithTop ℚ)<v (G p ξ α * W^p / D₀^p - 1)) :
    d.c g=k ∧ d.n g=0 := by
  apply compare d hz ha hb fixed e f w d0 spec
  apply compare_gt d.prim hz (d.fix g) iso
  rwa [ratio_power d e]

theorem corrected (d : Data p Γ ξ α β γ) (hz : v (ξ-1)=1)
    (ha : 1<v α) (hb : Close v β) (fixed : g • β=β)
    (e : V^p=G p ξ 1) (f : g • V=V) (w : Close v ((g • W)/W))
    (d0 : D₀≠0) (spec : g • D₀=ξ^k.val*D₀) (iso : Isometric v g)
    (u : v (U₀^p)=0) (Ufix : g • U₀=U₀)
    (bound : (p:WithTop ℚ)<v (G p ξ α * W^p / D₀^p - U₀^p)) :
    d.c g=k ∧ d.n g=0 := by
  have un := unit_ne u
  apply strict (D₀:=D₀*U₀) d hz ha hb fixed e f w (mul_ne_zero d0 (fun q => un (by
    rw [q,zero_pow (NeZero.ne p)]))) (k:=k) (by rw [smul_mul',spec,Ufix,mul_assoc]) iso
  rw [mul_pow,←div_div,show G p ξ α * W^p / D₀^p / U₀^p - 1 =
    (G p ξ α * W^p / D₀^p - U₀^p) / U₀^p by field_simp [un],
    div_eq_mul_inv _ (U₀^p),v.map_mul,v.map_inv,u,neg_zero,add_zero]
  exact bound

theorem endpoint (d : Data p Γ ξ α β γ) (hz : v (ξ-1)=1)
    (ha : 1<v α) (hb : Close v β) (fixed : g • β=β)
    (e : V^p=G p ξ 1) (f : g • V=V) (inert : Inertia v g)
    (bound : (p:WithTop ℚ)≤v (G p ξ α - 1)) :
    d.c g=0 ∧ d.n g=0 := by
  have w : Close v ((g • (1:L))/1) := by simpa using Close.one v
  apply compare d hz ha hb fixed e f w (D₀:=(1:L)) one_ne_zero (k:=0) (by simp)
  apply compare_ge d.prim hz (d.fix g) inert
  simpa [ratio_power d e] using bound

theorem open_interval (d : Data p Γ ξ α β γ) (hz : v (ξ-1)=1)
    (ha : 1<v α) (hb : Close v β) (fixed : g • β=β)
    (e : V^p=G p ξ 1) (f : g • V=V) (w : Close v ((g • W)/W))
    (d0 : D₀≠0) (spec : g • D₀=ξ^k.val*D₀) (inert : Inertia v g)
    (depth : ((p-1:ℕ):WithTop ℚ)≤v z)
    (first : (p:WithTop ℚ)≤v (G p ξ α - (1+z)))
    (second : (p:WithTop ℚ)≤v (W^p/D₀^p - (1-z))) :
    d.c g=k ∧ d.n g=0 := by
  apply compare d hz ha hb fixed e f w d0 spec
  apply compare_ge d.prim hz (d.fix g) inert
  rw [ratio_power d e,mul_div_assoc]
  exact cancel (Fact.out : p.Prime).two_le depth first second

#print axioms poly_move
#print axioms corrected
#print axioms endpoint
#print axioms open_interval
end
end Proofs.Beal.VariableSplitFiltrationDeep
