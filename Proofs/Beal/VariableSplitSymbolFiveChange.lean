module

public import Proofs.Beal.VariableSplitSymbolSwap
public import Proofs.Beal.VariableSplitSymbolChange
import Mathlib.Tactic

/-! # The five-term cochain is independent of all compatible roots

A change of roots and the action of a group element both respect products
and quotients of roots. The five signed corrections therefore cancel by
the same alternating identity as the boundary of the five terms.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolFiveChange
open VariableSplitSymbolProduct VariableSplitSymbolCochain
open VariableSplitSymbolChange VariableSplitSymbolSwap
open VariableSplitCocycle (alternating)
noncomputable section
set_option maxHeartbeats 1100000

variable {q : ℕ} [Fact q.Prime] {L : Type*} [Field L]
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ L] {ξ η : L}

private def Shift (ξ : L) (a : ZMod q) (x y : L) : Prop := y = ξ^a.val * x

namespace Shift
variable {u u' v v' : L} {a b : ZMod q}

private theorem exists_of_pow (prim : IsPrimitiveRoot ξ q) (hu : u ≠ 0) (e : u'^q = u^q) :
    ∃ i : ZMod q, Shift ξ i u u' := by
  have h : (u'/u)^q = 1 := by rw [div_pow,e,div_self (pow_ne_zero _ hu)]
  exact ⟨digit prim h,(div_eq_iff hu).mp (digit_spec prim h)⟩

private theorem mul (h : Shift ξ a u u') (k : Shift ξ b v v') (prim : IsPrimitiveRoot ξ q) :
    Shift ξ (a+b) (u*v) (u'*v') := by
  unfold Shift at *
  rw [h,k,pow_add_mod prim,mul_mul_mul_comm]

private theorem div (h : Shift ξ a u u') (k : Shift ξ b v v') (prim : IsPrimitiveRoot ξ q) :
    Shift ξ (a-b) (u/v) (u'/v') := by
  have e : ξ^(a-b).val = ξ^a.val / ξ^b.val := by
    rw [eq_div_iff (pow_ne_zero b.val (prim.ne_zero (NeZero.ne q))),
      ←pow_add_mod prim,sub_add_cancel]
  unfold Shift at *
  rw [h,k,e,div_mul_div_comm]

private theorem uniq (h : Shift ξ a u u') (prim : IsPrimitiveRoot ξ q)
    (hu : u ≠ 0) (e : u' = ξ^b.val*u) : b = a :=
  unique prim (mul_right_cancel₀ hu (e.symm.trans h))

private theorem correction {w w' : L} (d : Data q Γ ξ u v w) (e : Data q Γ ξ u' v' w')
    (h : Shift ξ a u u') (k : Shift ξ b v v') (g : Γ) :
    C e g = C d g + b*d.m g - a*d.n g := by
  unfold Shift at h k
  subst u' v'
  rw [C,C,alternating,alternating,change_c d a b e,change_m d a b e,change_n d a b e]
  ring
end Shift

omit [Fact q.Prime] in
/-- The complement of Y/X forces the power of the fifth root. -/
theorem fifth (d : Five q Γ ξ) : d.t^q = d.x^q - d.y^q := by
  have h := d.R.pair
  rw [div_pow,div_pow,div_eq_iff (pow_ne_zero q d.X.a),sub_mul,one_mul,
    div_mul_cancel₀ _ (pow_ne_zero q d.X.a)] at h
  exact h

theorem coordinates (d : Five q Γ ξ) (g : Γ) :
    d.R.m g = d.Y.m g - d.X.m g ∧
    d.S.m g = d.Y.m g + d.X.n g - (d.X.m g + d.Y.n g) ∧
    d.S.n g = d.R.n g + d.X.m g - (d.X.m g + d.Y.n g) ∧
    d.Z.m g = d.X.n g - d.Y.n g ∧
    d.Z.n g = d.R.n g + d.X.m g - d.Y.n g := by
  let f := MulSemiringAction.toRingHom Γ L g
  have hx : Shift ξ (d.X.m g) d.x (f d.x) := d.X.m_spec g
  have hy : Shift ξ (d.Y.m g) d.y (f d.y) := d.Y.m_spec g
  have ha : Shift ξ (d.X.n g) d.a (f d.a) := d.X.n_spec g
  have hb : Shift ξ (d.Y.n g) d.b (f d.b) := d.Y.n_spec g
  have ht : Shift ξ (d.R.n g + d.X.m g) d.t (f d.t) := by
    have h : Shift ξ (d.R.n g) (d.t/d.x) (f (d.t/d.x)) := d.R.n_spec g
    simpa only [←map_mul,div_mul_cancel₀ _ d.X.a] using h.mul hx d.X.prim
  have h₁ := hy.div hx d.X.prim
  have h₂ := (hy.mul ha d.X.prim).div (hx.mul hb d.X.prim) d.X.prim
  have h₃ := ht.div (hx.mul hb d.X.prim) d.X.prim
  have h₄ := ha.div hb d.X.prim
  have h₅ := ht.div hb d.X.prim
  simp only [←map_mul,←map_div₀] at h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁.uniq d.X.prim d.R.a (d.R.m_spec g),h₂.uniq d.X.prim d.S.a (d.S.m_spec g),
    h₃.uniq d.X.prim d.S.b (d.S.n_spec g),h₄.uniq d.X.prim d.Z.a (d.Z.m_spec g),
    h₅.uniq d.X.prim d.Z.b (d.Z.n_spec g)⟩

/-- Equality of the two original arguments suffices, even when the five
basic roots satisfy additional multiplicative relations. -/
theorem change (d e : Five q Γ ξ) (hx : e.x^q = d.x^q) (hy : e.y^q = d.y^q) (g : Γ) :
    e.χ g = d.χ g := by
  have h := d.X.prim
  have nt : d.t ≠ 0 := by
    intro z
    exact d.R.b (by rw [z,zero_div])
  obtain ⟨x,xx⟩ := Shift.exists_of_pow h d.X.a hx
  obtain ⟨y,yy⟩ := Shift.exists_of_pow h d.Y.a hy
  obtain ⟨a,aa⟩ := Shift.exists_of_pow h d.X.b
    (show e.a^q = d.a^q by rw [e.X.pair,d.X.pair,hx])
  obtain ⟨b,bb⟩ := Shift.exists_of_pow h d.Y.b
    (show e.b^q = d.b^q by rw [e.Y.pair,d.Y.pair,hy])
  obtain ⟨t,tt⟩ := Shift.exists_of_pow h nt
    (show e.t^q = d.t^q by rw [fifth e,fifth d,hx,hy])
  obtain ⟨rm,sm,sn,zm,zn⟩ := coordinates d g
  rw [Five.χ,Five.χ,Shift.correction d.X e.X xx aa,Shift.correction d.Y e.Y yy bb,
    Shift.correction d.R e.R (yy.div xx h) (tt.div xx h),
    Shift.correction d.S e.S ((yy.mul aa h).div (xx.mul bb h) h) (tt.div (xx.mul bb h) h),
    Shift.correction d.Z e.Z (aa.div bb h) (tt.div bb h),rm,sm,sn,zm,zn]
  ring

theorem change_of_eq (d : Five q Γ ξ) (e : Five q Γ η) (h : η = ξ)
    (hx : e.x^q = d.x^q) (hy : e.y^q = d.y^q) (g : Γ) : e.χ g = d.χ g := by
  subst η
  exact change d e hx hy g

/-- Pulling back the action, with no condition on chosen roots. -/
def Pull (Γ : Type*) [Group Γ] [MulSemiringAction Γ L] (σ : L ≃+* L) : Prop :=
  ∀ g : Γ, ∃ g' : Γ, ∀ z : L, g • σ z = σ (g' • z)

variable (σ : L ≃+* L) (pull : Pull Γ σ)

omit [Fact q.Prime] in
include pull in
theorem map_data {u v w : L} (d : Data q Γ ξ u v w) :
    Data q Γ (σ ξ) (σ u) (σ v) (σ w) where
  prim := d.prim.map_of_injective σ.injective
  fix g := by
    obtain ⟨g',hg⟩ := pull g
    rw [hg,d.fix]
  a := (map_ne_zero_iff σ σ.injective).mpr d.a
  b := (map_ne_zero_iff σ σ.injective).mpr d.b
  pair := by rw [←map_pow,d.pair,map_sub,map_one,map_pow]
  invariant g := by
    obtain ⟨g',hg⟩ := pull g
    rw [←map_pow,hg,d.invariant]
  root := by
    change (σ.toRingHom w)^q = G q (σ.toRingHom ξ) (σ.toRingHom u) / G q (σ.toRingHom ξ) 1
    rw [←map_pow,d.root,map_div₀,map_G,map_G,map_one]

/-- Transport all five pairs under the same field automorphism. -/
def moved (d : Five q Γ ξ) (σ : L ≃+* L) (pull : Pull Γ σ) : Five q Γ (σ ξ) where
  x := σ d.x
  y := σ d.y
  a := σ d.a
  b := σ d.b
  t := σ d.t
  γX := σ d.γX
  γY := σ d.γY
  γR := σ d.γR
  γS := σ d.γS
  γZ := σ d.γZ
  X := map_data σ pull d.X
  Y := map_data σ pull d.Y
  R := by simpa only [map_div₀] using map_data σ pull d.R
  S := by simpa only [map_div₀,map_mul] using map_data σ pull d.S
  Z := by simpa only [map_div₀] using map_data σ pull d.Z

private theorem mapped {u v w u' v' w' : L} (d : Data q Γ ξ u v w)
    (e : Data q Γ (σ ξ) u' v' w') (hu : σ u = u') (hv : σ v = v') (hw : σ w = w')
    {g g' : Γ} (he : ∀ z : L, g • σ z = σ (g' • z)) :
    C e g = C d g' := by
  subst u' v' w'
  obtain ⟨m,n,c⟩ := VariableSplitSymbolTransport.mapped d σ.toRingHom rfl e he
  change e.c g = d.c g' at c
  change e.m g = d.m g' at m
  change e.n g = d.n g' at n
  rw [C,C,alternating,alternating,c,m,n]

theorem move_character (d : Five q Γ ξ) {g g' : Γ}
    (he : ∀ z : L, g • σ z = σ (g' • z)) :
    (moved d σ pull).χ g = d.χ g' := by
  let e := moved d σ pull
  rw [Five.χ,Five.χ,mapped σ d.X e.X rfl rfl rfl he,mapped σ d.Y e.Y rfl rfl rfl he,
    mapped σ d.R e.R (map_div₀ σ _ _) (map_div₀ σ _ _) rfl he,
    mapped σ d.S e.S (by simp only [map_div₀,map_mul]; rfl)
      (by simp only [map_div₀,map_mul]; rfl) rfl he,
    mapped σ d.Z e.Z (map_div₀ σ _ _) (map_div₀ σ _ _) rfl he]

#print axioms move_character
#print axioms fifth
#print axioms change
#print axioms change_of_eq
end
end Proofs.Beal.VariableSplitSymbolFiveChange
