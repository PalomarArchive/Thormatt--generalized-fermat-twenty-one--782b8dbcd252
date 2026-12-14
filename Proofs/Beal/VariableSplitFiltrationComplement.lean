module

public import Proofs.Beal.VariableSplitFiltrationNormalize
public import Proofs.Beal.VariableSplitFiltrationLog
public import Proofs.Beal.VariableSplitSymbolChange
import Mathlib.Tactic

/-! # Choosing the complementary root and evaluating the cochain

The near root is unique among the translates by p-th roots of unity.
For an arbitrary original choice the difference is the corresponding
Kummer multiple. The fixed root of G(1) is constructed internally.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationComplement
open VariableSplitSymbolProduct VariableSplitSymbolCochain VariableSplitSymbolChange
  VariableSplitFiltrationInertia VariableSplitFiltrationNormalize
  VariableSplitFiltrationExponential
noncomputable section
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]
  {π ξ α β γ D₀ : L} {v : AddValuation L (WithTop ℚ)}
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ L] {g : Γ} {k : ZMod p}

theorem near (d : Data p Γ ξ α β γ) (hz : v (ξ-1)=1)
    (h : (p:WithTop ℚ)+1≤v (α^p)) :
    ∃! s : ZMod p, Close v (ξ^s.val*β) := by
  have a : (p:WithTop ℚ)<v (β^p-1) := by
    rw [d.pair,show 1-α^p-1= -(α^p) by ring,v.map_neg]
    exact lt_of_lt_of_le (by norm_cast;omega) h
  obtain ⟨i,hi⟩ := root_gt d.prim a
  have z := unit (show 0<v (ξ-1) by rw [hz];exact zero_lt_one)
  have l := close_div hi (show v (ξ^i)=0 by simp [v.map_pow,z])
  let s := -(i:ZMod p)
  have t : ξ^s.val*ξ^i=1 := by
    rw [pow_eq_pow_mod i d.prim.pow_eq_one,←ZMod.val_natCast,←pow_add_mod d.prim]
    simp [s]
  have q : Close v (ξ^s.val*β) := by
    rw [show ξ^s.val*β=β/ξ^i by
      apply (eq_div_iff (pow_ne_zero i (d.prim.ne_zero (NeZero.ne p)))).mpr
      rw [mul_right_comm,t,one_mul]]
    exact l
  refine ⟨s,q,?_⟩
  intro j hj
  apply separate d.prim hz
  have u := hj.div q
  rwa [mul_div_mul_right _ _ d.b] at u

variable [Infinite L]

theorem evaluate (d : Data p Γ ξ α β γ) (hp : 3<p) (hπ : v π=1)
    (ram : π^(p-1)= -(p:L)) (hz : v (ξ-1)=1) (delta : 2≤v (ξ-1-π))
    (h : (p:WithTop ℚ)+1≤v (α^p)) (hb : Close v β)
    (gp : g • π=π) (iso : Isometric v g)
    (e₀ : D₀^p=transport p (α^p/π^p)) (spec : g • D₀=ξ^k.val*D₀) :
    d.c g=k ∧ d.n g=0 :=
  cochain d hπ ram hz delta h hb (power d.prim hp) (fixed (d.fix g)) gp iso e₀ spec

theorem arbitrary (d : Data p Γ ξ α β γ) (hp : 3<p) (hπ : v π=1)
    (ram : π^(p-1)= -(p:L)) (hz : v (ξ-1)=1) (delta : 2≤v (ξ-1-π))
    (h : (p:WithTop ℚ)+1≤v (α^p)) (gp : g • π=π) (iso : Isometric v g)
    (e₀ : D₀^p=transport p (α^p/π^p)) (spec : g • D₀=ξ^k.val*D₀) :
    ∃ s : ZMod p, Close v (ξ^s.val*β) ∧ d.c g+s*d.m g=k ∧ d.n g=0 := by
  obtain ⟨s,hs,_⟩ := near d hz h
  let d' := changed d 0 s
  have e := evaluate d' hp hπ ram hz delta (by simpa using h) hs gp iso
    (by simpa using e₀ : D₀^p=transport p ((ξ^(0:ZMod p).val*α)^p/π^p)) spec
  rw [change_c d 0 s d',change_n d 0 s d',zero_mul,sub_zero] at e
  exact ⟨s,hs,e⟩

#print axioms near
#print axioms evaluate
#print axioms arbitrary
end
end Proofs.Beal.VariableSplitFiltrationComplement
