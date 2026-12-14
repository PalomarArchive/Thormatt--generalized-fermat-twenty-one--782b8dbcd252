module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! # Variation of the top nonzero depth in a local five-term function

For an arbitrary discretely valued field with prime residue field, an exact
five-term identity and a cutoff give a linear response to multiplying a top
argument by a principal unit. No continuity input is needed.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationTop
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {K : Type*} [Field K] {p : ℕ}

/-- Valuation, uniformizer and residue coordinates. Only the values of
the total residue function on integral elements are used. -/
structure Place (K : Type*) [Field K] (p : ℕ) where
  v : AddValuation K (WithTop ℤ)
  π : K
  uniform : v π = 1
  r : K → ZMod p
  one : r 1 = 1
  sub : ∀ {x y}, 0 ≤ v x → 0 ≤ v y → r (x-y) = r x - r y
  mul : ∀ {x y}, 0 ≤ v x → 0 ≤ v y → r (x*y) = r x * r y
  ker : ∀ {x}, 0 ≤ v x → (r x = 0 ↔ 1 ≤ v x)
  s : ZMod p → K
  sec : ∀ {x}, x ≠ 0 → v (s x) = 0
  lift : ∀ {x}, x ≠ 0 → r (s x) = x
  s_one : s 1 = 1
  s_mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → s (x*y) = s x * s y

variable {P : Place K p} {x y a b u t : K} {n k : ℕ}

def Near (P : Place K p) (x : K) (n : ℕ) : Prop := (n : WithTop ℤ) ≤ P.v x
def UnitAt (P : Place K p) (x : K) : Prop := P.v x = 0
def Principal (P : Place K p) (x : K) : Prop := Near P (1-x) 1

theorem Near.lower (h : Near P x n) (l : k ≤ n) : Near P x k :=
  le_trans (Nat.cast_le.mpr l) h

theorem Near.int (h : Near P x n) : 0 ≤ P.v x := by
  simpa [Near] using h.lower (Nat.zero_le n)

theorem Near.mul (h : Near P x n) (g : Near P y k) : Near P (x*y) (n+k) := by
  unfold Near
  rw [P.v.map_mul, Nat.cast_add]
  exact add_le_add h g

theorem Near.byInt (h : Near P x n) (g : 0 ≤ P.v y) : Near P (x*y) n := by
  unfold Near
  rw [P.v.map_mul]
  exact le_add_of_le_of_nonneg h g

theorem Near.sub (h : Near P x n) (g : Near P y n) : Near P (x-y) n :=
  P.v.map_le_sub h g

theorem UnitAt.ne (h : UnitAt P x) : x ≠ 0 :=
  P.v.ne_top_iff.mp (by rw [show P.v x=0 from h]; exact WithTop.zero_ne_top)

theorem UnitAt.int (h : UnitAt P x) : 0 ≤ P.v x := Eq.ge h
theorem UnitAt.mul (h : UnitAt P x) (g : UnitAt P y) : UnitAt P (x*y) := by
  unfold UnitAt at *
  rw [P.v.map_mul,h,g,zero_add]

theorem UnitAt.inv (h : UnitAt P x) : UnitAt P x⁻¹ := by
  unfold UnitAt at *
  rw [P.v.map_inv,h,neg_zero]

theorem UnitAt.div (h : UnitAt P x) (g : UnitAt P y) : UnitAt P (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul g.inv

theorem UnitAt.res [NeZero p] (h : UnitAt P x) : P.r x ≠ 0 := by
  intro e
  have := (P.ker h.int).mp e
  rw [show P.v x = 0 from h] at this
  exact not_le_of_gt zero_lt_one this

theorem Near.div (h : Near P x n) (g : UnitAt P y) : Near P (x/y) n := by
  rw [div_eq_mul_inv]
  exact h.byInt g.inv.int

theorem Near.shift (h : Near P x n) (hn : 0 < n) : UnitAt P (1-x) := by
  have h1 : (1 : WithTop ℤ) ≤ P.v x := by simpa [Near] using h.lower hn
  unfold UnitAt
  rw [sub_eq_add_neg,P.v.map_add_eq_of_lt_left,P.v.map_one]
  rw [P.v.map_one,P.v.map_neg]
  exact lt_of_lt_of_le zero_lt_one h1

theorem Principal.unit (h : Principal P x) : UnitAt P x := by
  have g : Near P (1-x) 1 := h
  simpa using g.shift (by decide)

theorem Principal.res (h : Principal P x) : P.r x = 1 := by
  have g : 0 ≤ P.v (1-x) := Near.int h
  have e := (P.ker g).mpr (by simpa [Near,Principal] using h)
  rw [P.sub (by simp) h.unit.int,P.one] at e
  exact (sub_eq_zero.mp e).symm

theorem UnitAt.same (h : UnitAt P x) (g : UnitAt P y) (e : P.r x=P.r y) :
    Principal P (x/y) := by
  have i := (P.ker (P.v.map_le_sub g.int h.int)).mp (by rw [P.sub g.int h.int,e,sub_self])
  have j : Near P (y-x) 1 := by simpa [Near] using i
  unfold Principal
  rw [show 1-x/y = (y-x)/y by field_simp [g.ne]]
  exact j.div g

theorem Place.res_div [Fact p.Prime] (P : Place K p) (h : 0 ≤ P.v x) (g : UnitAt P y) :
    P.r (x/y) = P.r x / P.r y := by
  apply (eq_div_iff g.res).mpr
  rw [← P.mul (by rw [div_eq_mul_inv,P.v.map_mul]; exact add_nonneg h g.inv.int) g.int,
    div_mul_cancel₀ _ g.ne]

theorem Place.uniform_ne (P : Place K p) : P.π ≠ 0 := by
  exact P.v.ne_top_iff.mp (by rw [P.uniform]; exact WithTop.coe_ne_top (a:=1))

theorem Place.power (P : Place K p) (n : ℕ) : Near P (P.π^n) n := by
  simp [Near, P.v.map_pow, P.uniform]

theorem Place.shift (P : Place K p) (hn : 0<n) (h : Near P x n) :
    P.r (1-x)=1 := by
  exact Principal.res (by simpa [Principal] using h.lower hn)

/-- Sign symmetries and the difference form of the five-term relation. -/
structure Five (f : K → ZMod p) : Prop where
  zero : f 0=0
  one : f 1=0
  inv : ∀ {x : K}, x ≠ 0 → f x⁻¹ = -f x
  comp : ∀ x : K, f (1-x) = -f x
  diff : ∀ {x y : K}, x ≠ 0 → 1-x ≠ 0 → y ≠ 0 → 1-y ≠ 0 →
    f x - f y = f ((x-y)/x) + f ((x-y)/(1-y)) - f ((x-y)/(x*(1-y)))

def Cut (P : Place K p) (f : K → ZMod p) (n : ℕ) : Prop :=
  ∀ {x}, Near P x (n+1) → f x = 0

variable {f : K → ZMod p}

theorem precision (F : Five f) (cut : Cut P f n)
    (x0 : x ≠ 0) (hx : 0 ≤ P.v x) (hx1 : UnitAt P (1-x))
    (hd : Near P (1-t) (n+1)) : f (x*t) = f x := by
  have ht : Principal P t := hd.lower (by omega)
  have ne := mul_ne_zero x0 ht.unit.ne
  have aux : UnitAt P (1-x*t) := by
    have z := (hd.byInt hx).lower (show 1 ≤ n+1 by omega)
    have hlt : P.v (1-x) < P.v ((1-t)*x) := by
      rw [show P.v (1-x)=0 from hx1]
      exact lt_of_lt_of_le zero_lt_one (by simpa [Near] using z)
    rw [show 1-x*t=1-x+(1-t)*x by ring, UnitAt, P.v.map_add_eq_of_lt_left hlt]
    exact hx1
  have g : Near P (x-x*t) (n+1) := by
    rw [show x-x*t=(1-t)*x by ring]
    exact hd.byInt hx
  have e := F.diff x0 hx1.ne ne aux.ne
  rw [show (x-x*t)/x = 1-t by field_simp,
      show (x-x*t)/(x*(1-x*t))=(1-t)/(1-x*t) by field_simp [aux.ne],
      cut hd,cut (g.div aux),cut (hd.div aux),zero_add,sub_zero] at e
  exact (sub_eq_zero.mp e).symm

/-- The fractional linear change used on a fixed disk. -/
def move (a x : K) := x*(1-a)/(1-a*x)

theorem moving (F : Five f) (x0 : x ≠ 0) (x1 : 1-x ≠ 0)
    (a1 : 1-a ≠ 0) (q : 1-a*x ≠ 0) :
    f x - f (move a x) = f (a*x) + f (a*(1-x)/(1-a*x)) - f a := by
  have c : 1-move a x = (1-x)/(1-a*x) := by
    unfold move
    exact sub_eq_of_eq_add (by rw [←add_div]; apply (eq_div_iff q).mpr; ring)
  have t : x - move a x = a*x*((1-x)/(1-a*x)) := by
    unfold move
    rw [←mul_div_assoc]
    exact sub_eq_of_eq_add (by rw [←add_div]; apply (eq_div_iff q).mpr; ring)
  rw [F.diff (y:=move a x) x0 x1 (div_ne_zero (mul_ne_zero x0 a1) q)
    (by rw [c]; exact div_ne_zero x1 q),c,t]
  congr 1
  · rw [add_comm]
    congr 1 <;> congr 1 <;> field_simp
  · congr 1
    field_simp [q,x1]

def change (f : K → ZMod p) (t a : K) : ZMod p := f (a*t)-f a

theorem Near.one_ratio (ay : Near P (a-b) n)
    (ub : UnitAt P (1-b)) : Near P (1-(1-a)/(1-b)) n := by
  rw [show 1-(1-a)/(1-b)=(a-b)/(1-b) by field_simp [ub.ne];ring]
  exact ay.div ub

theorem top_split (F : Five f) (cut : Cut P f n) (hn : 0<n)
    (ha : Near P a n) (ht : Principal P t) (x0 : x ≠ 0)
    (hx : 0 ≤ P.v x) (hx1 : UnitAt P (1-x)) :
    change f t a = change f t (a*x) + change f t (a*(1-x)/(1-a*x)) := by
  have hat := ha.byInt ht.unit.int
  have ax := (ha.byInt hx).shift hn
  have atx := (hat.byInt hx).shift hn
  have au := ha.shift hn
  have atu := hat.shift hn
  have ra : Near P (a-a*t) (n+1) := by rw [← mul_one_sub]; exact ha.mul ht
  have rax : Near P (a*x-a*t*x) (n+1) := by rw [←sub_mul]; exact ra.byInt hx
  have r1 : Near P (1-(1-a*t)/(1-a)) (n+1) := by
    apply Near.one_ratio _ au
    rw [←neg_sub a]
    unfold Near
    rwa [P.v.map_neg]
  have r2 := rax.one_ratio atx
  have mx : 0 ≤ P.v (move a x) := by
    unfold move
    rw [div_eq_mul_inv,P.v.map_mul,P.v.map_mul]
    exact add_nonneg (add_nonneg hx au.int) ax.inv.int
  have m1 : UnitAt P (1-move a x) := by
    rw [show 1-move a x=(1-x)/(1-a*x) by
      unfold move
      exact sub_eq_of_eq_add (by rw [←add_div]; apply (eq_div_iff ax.ne).mpr; ring)]
    exact hx1.div ax
  have m0 : move a x ≠ 0 := div_ne_zero (mul_ne_zero x0 au.ne) ax.ne
  have rm : f (move (a*t) x) = f (move a x) := by
    have pp : Near P (1-((1-a*t)/(1-a))*((1-a*x)/(1-a*t*x))) (n+1) := by
      have u := atu.div au
      have l := r2.byInt u.int
      rw [show 1-((1-a*t)/(1-a))*((1-a*x)/(1-a*t*x)) =
        (1-((1-a*x)/(1-a*t*x)))*((1-a*t)/(1-a)) + (1-(1-a*t)/(1-a)) by ring]
      exact P.v.map_le_add l r1
    rw [← precision F cut m0 mx m1 pp]
    congr 1
    unfold move
    rw [div_mul_div_comm,div_mul_div_comm]
    apply (div_eq_div_iff atx.ne (mul_ne_zero ax.ne (mul_ne_zero au.ne atx.ne))).mpr
    ring
  have rz : f (a*t*(1-x)/(1-a*t*x)) = f (a*(1-x)/(1-a*x)*t) := by
    by_cases az : a=0
    · simp [az]
    have l : Near P (a*(1-x)/(1-a*x)*t) n :=
      ((ha.byInt hx1.int).div ax).byInt ht.unit.int
    have nn := mul_ne_zero (div_ne_zero (mul_ne_zero az hx1.ne) ax.ne) ht.unit.ne
    rw [←precision F cut nn l.int (l.shift hn) r2]
    congr 1
    field_simp [ax.ne,atx.ne]
  have d := moving F x0 hx1.ne atu.ne atx.ne
  rw [rm,rz,show a*t*x=a*x*t by ring] at d
  unfold change
  linear_combination d - (moving F x0 hx1.ne au.ne ax.ne)

variable [Fact p.Prime]

theorem UnitAt.of_res (hx : 0 ≤ P.v x) (ne : P.r x ≠ 0) : UnitAt P x := by
  have s := mt (P.ker hx).mpr ne
  have fin : P.v x ≠ ⊤ := fun q => s (by rw [q]; exact le_top)
  let i := (P.v x).untop fin
  have e : (i : WithTop ℤ) = P.v x := WithTop.coe_untop _ fin
  unfold UnitAt
  rw [←e] at hx s ⊢
  norm_cast at hx s ⊢
  omega

theorem UnitAt.compl (h : UnitAt P x) (e : P.r x ≠ 1) : UnitAt P (1-x) :=
  UnitAt.of_res (P.v.map_le_sub (by simp) h.int)
    (by rw [P.sub (by simp) h.int,P.one]; exact sub_ne_zero.mpr e.symm)

theorem change_same (F : Five f) (cut : Cut P f n) (hn : 0<n)
    (ht : Principal P t) (hu : UnitAt P u) (hy : UnitAt P y) (e : P.r u=P.r y) :
    change f t (P.π^n*u) = change f t (P.π^n*y) := by
  by_cases eq : u=y
  · rw [eq]
  let x := (u-y)/(u*(1-P.π^n*y))
  have q := ((P.power n).byInt hy.int).shift hn
  have x0 : x ≠ 0 := div_ne_zero (sub_ne_zero.mpr eq) (hu.mul q).ne
  have x1 : Near P x 1 := by
    apply Near.div _ (hu.mul q)
    have sub := (P.ker (P.v.map_le_sub hu.int hy.int)).mp (by rw [P.sub hu.int hy.int,e,sub_self])
    simpa [Near] using sub
  have a := (P.power n).byInt hu.int
  have ax := a.mul x1
  rw [top_split F cut hn a ht x0 x1.int (x1.shift (by decide))]
  have r : P.π^n*u*(1-x)/(1-P.π^n*u*x) = P.π^n*y := by
    apply (div_eq_iff (ax.shift (by omega)).ne).mpr
    have xx : x*(u*(1-P.π^n*y))=u-y := div_mul_cancel₀ _ (hu.mul q).ne
    linear_combination -P.π^n*xx
  rw [r,show change f t (P.π^n*u*x)=0 by
    rw [change,cut (ax.byInt ht.unit.int),cut ax,sub_self],zero_add]

theorem linear_of_add {g : ZMod p → ZMod p}
    (a : ∀ r s : ZMod p, r≠0 → s≠0 → r+s≠0 → g (r+s)=g r+g s)
    (r : ZMod p) (hr : r ≠ 0) : g r = r * g 1 := by
  have h : ∀ k : ℕ, 0<k → k<p → g k = k * g 1 := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro _ lt
      by_cases hk : k=0
      · simp [hk]
      have pos : 0<k := Nat.pos_of_ne_zero hk
      have ne : (k:ZMod p) ≠ 0 := by
        intro e
        have w := ZMod.val_natCast_of_lt (a:=k) (n:=p) (by omega)
        rw [e,ZMod.val_zero] at w
        omega
      have nn : (k:ZMod p)+1 ≠ 0 := by
        intro e
        have w := ZMod.val_natCast_of_lt lt
        rw [Nat.cast_succ,e,ZMod.val_zero] at w
        omega
      rw [Nat.cast_succ,a _ _ ne one_ne_zero nn,ih pos (by omega),add_mul,one_mul]
  simpa using h r.val (by exact Nat.pos_of_ne_zero (fun e => hr (by
    rw [← ZMod.natCast_zmod_val r,e,Nat.cast_zero]))) r.val_lt

theorem linear_of_split {g : ZMod p → ZMod p}
    (a : ∀ r x : ZMod p, r≠0 → x≠0 → x≠1 →
       g r=g (r*x)+g (r*(1-x))) (r : ZMod p) (hr : r ≠ 0) : g r = r * g 1 := by
  apply linear_of_add _ _ hr
  intro u v un vn sn
  have t : u/(u+v) ≠ 1 := by
    intro eq
    have := (div_eq_one_iff_eq sn).mp eq
    exact vn (by linear_combination -this)
  rw [a _ _ sn (div_ne_zero un sn) t,mul_div_cancel₀ _ sn,mul_one_sub,
    mul_div_cancel₀ _ sn,add_sub_cancel_left]

theorem top_linear (F : Five f) (cut : Cut P f n) (hn : 0<n)
    (ht : Principal P t) (hu : UnitAt P u) :
    change f t (P.π^n*u) = P.r u * change f t (P.π^n) := by
  let g : ZMod p → ZMod p := fun x => change f t (P.π^n*P.s x)
  have ev : ∀ v : K, UnitAt P v → change f t (P.π^n*v)=g (P.r v) := by
    intro v hv
    exact change_same F cut hn ht hv (P.sec hv.res) (P.lift hv.res).symm
  have lin : ∀ r x : ZMod p, r≠0 → x≠0 → x≠1 →
       g r=g (r*x)+g (r*(1-x)) := by
    intro r x rn xn x1
    have e : UnitAt P (P.s r) := P.sec rn
    have d : UnitAt P (P.s x) := P.sec xn
    have c := d.compl (by rw [P.lift xn]; exact x1)
    have a := (P.power n).byInt e.int
    have q := (a.byInt d.int).shift hn
    change change f t (P.π^n*P.s r) = _
    rw [top_split F cut hn a ht d.ne d.int c]
    conv_lhs => lhs; arg 3; rw [mul_assoc]
    rw [show P.π^n*P.s r*(1-P.s x)/(1-P.π^n*P.s r*P.s x) =
         P.π^n*(P.s r*(1-P.s x)/(1-P.π^n*P.s r*P.s x)) by ring,
       ev _ (e.mul d),ev _ ((e.mul c).div q),P.res_div (e.mul c).int q,
       P.shift hn (a.byInt d.int),div_one,P.mul e.int d.int,P.mul e.int c.int,
       P.sub (by simp) d.int,P.one,P.lift rn,P.lift xn]
  rw [ev u hu,linear_of_split lin _ hu.res]
  simp [g,P.s_one]

#print axioms top_linear
end
end Proofs.Beal.VariableSplitFiltrationTop
