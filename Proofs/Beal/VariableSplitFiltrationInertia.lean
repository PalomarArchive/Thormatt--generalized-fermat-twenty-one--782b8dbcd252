module

public import Proofs.Beal.VariableSplitSymbolCochain
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # Removing a near p-th power in the local cyclic cochain

Normalize the additive valuation by v(ξ−1)=1. A product estimate points
to one nearby root of unity. At the exact threshold inertia is enough,
while beyond it an arbitrary isometric automorphism fixing ξ suffices.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationInertia
open VariableSplitSymbolProduct VariableSplitSymbolCochain
noncomputable section
set_option maxHeartbeats 1000000

variable {L : Type*} [Field L] {p : ℕ} {x y ξ α β γ : L}
    {v : AddValuation L (WithTop ℚ)}

def Close (v : AddValuation L (WithTop ℚ)) (x : L) : Prop := 1 < v (x-1)

theorem unit (h : 0 < v (x-1)) : v x=0 := by
  have t := v.map_add_eq_of_lt_left (show v 1 < v (x-1) by simpa using h)
  simpa using t

theorem Close.unit (h : Close v x) : v x=0 := VariableSplitFiltrationInertia.unit
  (lt_trans zero_lt_one h)

theorem unit_ne (h : v x=0) : x ≠ 0 := v.ne_top_iff.mp (by rw [h];exact WithTop.zero_ne_top)

theorem Close.one (v : AddValuation L (WithTop ℚ)) : Close v 1 := by simp [Close]

theorem Close.mul (h : Close v x) (l : Close v y) : Close v (x*y) := by
  rw [Close,show x*y-1=(x-1)*y+(y-1) by ring]
  apply v.map_lt_add _ l
  rwa [v.map_mul,l.unit,add_zero]

theorem Close.pow (h : Close v x) (n : ℕ) : Close v (x^n) := by
  induction n with
  | zero => rw [pow_zero];exact one v
  | succ n ih => rw [pow_succ];exact ih.mul h

theorem close_div (t : 1 < v (x-y)) (h : v y=0) : Close v (x/y) := by
  rw [Close,show x/y-1=(x-y)/y by field_simp [unit_ne h],div_eq_mul_inv,v.map_mul,v.map_inv,
    h,neg_zero,add_zero]
  exact t

theorem Close.div (h : Close v x) (l : Close v y) : Close v (x/y) := by
  apply close_div _ l.unit
  rw [show x-y=x-1+ -(y-1) by ring]
  exact v.map_lt_add h (by rwa [v.map_neg])

theorem near_prefix (z : v ξ=0) (ha : 1<v α) (hb : Close v β) (n : ℕ) :
    Close v (normalized ξ α β n) := by
  induction n with
  | zero => simpa [normalized,P] using Close.one v
  | succ i ih =>
    rw [normalized_succ]
    apply ih.mul
    apply Close.div _ hb
    rw [Close,show (1-ξ^i*α)-1= -(ξ^i*α) by ring,v.map_neg,v.map_mul,v.map_pow,z]
    simpa using ha

theorem factorization [NeZero p] (prim : IsPrimitiveRoot ξ p) (x : L) :
    x^p-1=∏ i ∈ Finset.range p, (x-ξ^i) := by
  classical
  have pos := NeZero.pos p
  have prod := prim.pow_sub_pow_eq_prod_sub_mul x (1:L) pos
  rw [one_pow] at prod
  rw [prod]
  symm
  apply Finset.prod_bij (fun i _ => ξ^i)
  · intro i _
    rw [Polynomial.mem_nthRootsFinset pos,pow_right_comm,prim.pow_eq_one,one_pow]
  · exact fun _ hi _ hj => prim.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  · intro y hy
    obtain ⟨i,hi,h⟩ := prim.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset pos 1).mp hy)
    exact ⟨i,Finset.mem_range.mpr hi,h⟩
  · intro i _
    rw [mul_one]

theorem product_le (f : ℕ → L) (n : ℕ) (h : ∀ i, i<n → v (f i)≤1) :
    v (∏ i ∈ Finset.range n, f i)≤n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,v.map_mul,Nat.cast_succ]
    exact add_le_add (ih (fun i a => h i (by omega))) (h n (by omega))

theorem product_lt (f : ℕ → L) (n : ℕ) (h : ∀ i, i<n+1 → v (f i)<1) :
    v (∏ i ∈ Finset.range (n+1), f i)<(n:WithTop ℚ)+1 := by
  rw [Finset.prod_range_succ,v.map_mul]
  have d := product_le f n (v:=v) (fun i a => (h i (by omega)).le)
  exact lt_of_le_of_lt (add_le_add_left d _) (by
    have e := h n (by omega)
    exact WithTop.add_lt_add_left (by simp) e)

variable [NeZero p]

theorem root_gt (prim : IsPrimitiveRoot ξ p) (h : (p:WithTop ℚ)<v (y^p-1)) :
    ∃ i : ℕ, 1<v (y-ξ^i) := by
  by_contra! bad
  rw [factorization prim] at h
  exact h.not_ge (product_le (fun i => y-ξ^i) p (fun i _ => bad i))

theorem root_ge (prim : IsPrimitiveRoot ξ p) (h : (p:WithTop ℚ)≤v (y^p-1)) :
    ∃ i : ℕ, 1≤v (y-ξ^i) := by
  by_contra! bad
  rw [factorization prim] at h
  obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  have a := product_lt (fun i => y-ξ^i) n (v:=v) (fun i _ => bad i)
  rw [eq,Nat.cast_succ] at h
  exact h.not_gt a

omit [NeZero p] in
theorem near_unit (hz : v (ξ-1)=1) {i : ℕ} (h : 1≤v (y-ξ^i)) : v y=0 := by
  have z := unit (show 0<v (ξ-1) by rw [hz];exact zero_lt_one)
  have t : v (ξ^i)=0 := by simp [v.map_pow,z]
  have l : v (ξ^i)<v (y-ξ^i) := by rw [t];exact zero_lt_one.trans_le h
  have e := v.map_add_eq_of_lt_left l
  rw [add_sub_cancel,t] at e
  exact e

variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ L] {g : Γ}

def Inertia (v : AddValuation L (WithTop ℚ)) (g : Γ) : Prop :=
  ∀ {x : L}, 0≤v x → 0<v (g • x-x)

def Isometric (v : AddValuation L (WithTop ℚ)) (g : Γ) : Prop :=
  ∀ x : L, v (g • x)=v x

theorem compare_gt (prim : IsPrimitiveRoot ξ p) (hz : v (ξ-1)=1)
    (fix : g • ξ=ξ) (iso : Isometric v g) (h : (p:WithTop ℚ)<v (y^p-1)) :
    Close v ((g • y)/y) := by
  obtain ⟨i,hi⟩ := root_gt prim h
  apply close_div _ (near_unit hz hi.le)
  have t : 1<v (g • (y-ξ^i)) := by rwa [iso]
  rw [smul_sub,smul_pow',fix] at t
  rw [show g • y-y=g • y-ξ^i+ -(y-ξ^i) by ring]
  exact v.map_lt_add t (by rwa [v.map_neg])

theorem compare_ge (prim : IsPrimitiveRoot ξ p) (hz : v (ξ-1)=1)
    (fix : g • ξ=ξ) (inert : Inertia v g) (h : (p:WithTop ℚ)≤v (y^p-1)) :
    Close v ((g • y)/y) := by
  obtain ⟨i,hi⟩ := root_ge prim h
  apply close_div _ (near_unit hz hi)
  let t := (y-ξ^i)/(ξ-1)
  have int : 0≤v t := by
    rw [show t=(y-ξ^i)*(ξ-1)⁻¹ by rw [←div_eq_mul_inv],v.map_mul,v.map_inv,hz]
    exact le_trans (show (0:WithTop ℚ) ≤ 1 + -1 by norm_cast;norm_num)
      (add_le_add_left hi _)
  have e : t*(ξ-1)=y-ξ^i := div_mul_cancel₀ _ (v.ne_top_iff.mp (by rw [hz];simp))
  have f := congrArg (fun u => g • u) e
  rw [smul_mul',smul_sub,smul_one,fix,smul_sub,smul_pow',fix] at f
  rw [show g • y-y=(g • t-t)*(ξ-1) by rw [sub_mul,f,e];ring,v.map_mul,hz]
  simpa using WithTop.add_lt_add_right (show (1:WithTop ℚ) ≠ ⊤ by simp) (inert int)

variable [Fact p.Prime]

omit [NeZero p] in
theorem separate (prim : IsPrimitiveRoot ξ p) (hz : v (ξ-1)=1) {i k : ZMod p}
    (h : Close v (ξ^i.val/ξ^k.val)) : i=k := by
  have t : ξ^i.val/ξ^k.val = ξ^(i-k).val := by
    apply (div_eq_iff (pow_ne_zero _ (prim.ne_zero (NeZero.ne p)))).mpr
    rw [←pow_add_mod prim,sub_add_cancel]
  by_contra ne
  rw [t] at h
  have q := h.pow ((i-k)⁻¹).val
  rw [←pow_mul_mod prim,mul_inv_cancel₀ (sub_ne_zero.mpr ne),ZMod.val_one,pow_one] at q
  exact (ne_of_lt q) hz.symm

variable {V W D₀ : L} {k : ZMod p}

def ratioRoot (γ V W D₀ : L) := γ*V*W/D₀

omit [Fact p.Prime] [NeZero p] in
theorem ratio_power (d : Data p Γ ξ α β γ) (e : V^p=G p ξ 1) :
    (ratioRoot γ V W D₀)^p=G p ξ α * W^p / D₀^p := by
  rw [ratioRoot,div_pow,mul_pow,mul_pow,d.root,e,div_mul_cancel₀ _ (G_one_ne d.prim)]

theorem compare (d : Data p Γ ξ α β γ) (hz : v (ξ-1)=1)
    (ha : 1<v α) (hb : Close v β) (fixed : g • β=β)
    (e : V^p=G p ξ 1) (f : g • V=V) (w : Close v ((g • W)/W))
    (d0 : D₀≠0) (spec : g • D₀=ξ^k.val*D₀)
    (root : Close v ((g • ratioRoot γ V W D₀)/ratioRoot γ V W D₀)) :
    d.c g=k ∧ d.n g=0 := by
  have z := unit (show 0<v (ξ-1) by rw [hz];exact zero_lt_one)
  have H := near_prefix z ha hb (d.m g).val
  have t := (root.div w).div H
  have wn : W≠0 := by
    intro u
    have q := unit_ne w.unit
    rw [u,div_zero] at q
    contradiction
  have vn : V≠0 := by
    intro u
    rw [u,zero_pow (NeZero.ne p)] at e
    exact G_one_ne d.prim e.symm
  have ws : g • W≠0 := by
    intro u
    have q := unit_ne w.unit
    rw [u,zero_div] at q
    contradiction
  have eq : ((g • ratioRoot γ V W D₀)/ratioRoot γ V W D₀) / ((g • W)/W) /
      normalized ξ α β (d.m g).val = ξ^(d.c g).val/ξ^k.val := by
    let φ := MulSemiringAction.toRingHom Γ L g
    change φ (γ*V*W/D₀) / (γ*V*W/D₀) / _ / _ = _
    rw [map_div₀,map_mul,map_mul,show φ γ = _ from d.c_action g,
      show φ V=V from f,show φ D₀=_ from spec,show φ W=g • W from rfl]
    have hn := unit_ne H.unit
    have gn := d.gamma_ne
    have xn := d.prim.ne_zero (NeZero.ne p)
    field_simp
  rw [eq] at t
  refine ⟨separate d.prim hz t,unique d.prim ?_⟩
  apply mul_right_cancel₀ d.b
  rw [←d.n_spec,fixed,ZMod.val_zero,pow_zero,one_mul]

#print axioms compare_gt
#print axioms compare_ge
#print axioms compare
end
end Proofs.Beal.VariableSplitFiltrationInertia
