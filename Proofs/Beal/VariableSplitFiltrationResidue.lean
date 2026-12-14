module

public import Proofs.Beal.VariableSplitFiltrationTop
import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic

/-! # The top residue function and its principal-unit correction

We use just one automorphism, with eigenvalue a nonsquare in the prime
residue field. The action distinguishes the top weight from its complement.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationResidue
open VariableSplitFiltrationTop
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 3300

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
variable {P : Place K p} {x y a u t : K} {n : ℕ} {f : K → ZMod p}

/-- One tame generator and a nonsquare eigenvalue. -/
structure Action (P : Place K p) where
  σ : K ≃+* K
  b : ZMod p
  bn : b ≠ 0
  z : ZMod p
  odd : ∀ r : ZMod p, r*r ≠ z
  pi : σ P.π = P.π * P.s b
  units : ∀ {u}, UnitAt P u → UnitAt P (σ u)
  res : ∀ {u}, UnitAt P u → P.r (σ u)=P.r u
  fixes : ∀ {r}, r ≠ 0 → σ (P.s r)=P.s r

def Eigen (A : Action P) (f : K → ZMod p) : Prop := ∀ x, f (A.σ x) = A.z * f x

structure UnitChar (P : Place K p) (L : K → ZMod p) : Prop where
  mul : ∀ {x y}, UnitAt P x → UnitAt P y → L (x*y)=L x + L y
  sec : ∀ {x}, x≠0 → L (P.s x)=0

theorem UnitChar.one {L : K → ZMod p} (l : UnitChar P L) : L 1=0 := by
  simpa [P.s_one] using l.sec one_ne_zero

theorem UnitChar.div {L : K → ZMod p} (l : UnitChar P L)
    (a : UnitAt P x) (b : UnitAt P y) : L (x/y)=L x-L y := by
  apply eq_sub_iff_add_eq.mpr
  rw [←l.mul (a.div b) b, div_mul_cancel₀ _ b.ne]

theorem Action.s_pow (A : Action P) (n : ℕ) : P.s A.b^n=P.s (A.b^n) := by
  induction n with
  | zero => simp [P.s_one]
  | succ n ih =>
    rw [pow_succ,pow_succ,ih,P.s_mul (pow_ne_zero _ A.bn) A.bn]

theorem Action.pi_pow (A : Action P) (n : ℕ) :
    A.σ (P.π^n) = P.π^n * P.s (A.b^n) := by
  rw [map_pow,A.pi,mul_pow,A.s_pow]

theorem split_argument (P : Place K p) (u : K) (hu : UnitAt P u) :
    Principal P (u / P.s (P.r u)) :=
  hu.same (P.sec hu.res) (P.lift hu.res).symm

def ell (P : Place K p) (f : K → ZMod p) (n : ℕ) (u : K) :=
  change f (u / P.s (P.r u)) (P.π ^ n)

def base (P : Place K p) (f : K → ZMod p) (n : ℕ) (r : ZMod p) :=
  f (P.π^n * P.s r)

theorem ell_char (F : Five f) (cut : Cut P f n) (hn : 0<n) :
    UnitChar P (ell P f n) := by
  constructor
  · intro x y hx hy
    have u := split_argument P x hx
    have v := split_argument P y hy
    have h := top_linear F cut hn v u.unit
    rw [u.res,one_mul,change] at h
    unfold ell
    rw [P.mul hx.int hy.int,P.s_mul hx.res hy.res,← div_mul_div_comm,change,
      ←mul_assoc]
    unfold change at *
    linear_combination h
  · intro x hx
    unfold ell
    rw [P.lift hx,div_self (UnitAt.ne (P.sec hx)),change,mul_one,sub_self]

theorem top_value (F : Five f) (cut : Cut P f n) (hn : 0<n) (hu : UnitAt P u) :
    f (P.π^n*u) = base P f n (P.r u) + P.r u * ell P f n u := by
  have h := top_linear F cut hn (split_argument P u hu)
    (show UnitAt P (P.s (P.r u)) from P.sec hu.res)
  rw [P.lift hu.res,change,mul_assoc,mul_div_cancel₀ _ (UnitAt.ne (P.sec hu.res))] at h
  exact sub_eq_iff_eq_add'.mp h

theorem ell_eigen {A : Action P} (F : Five f) (cut : Cut P f n) (hn : 0<n)
    (E : Eigen A f) (hu : UnitAt P u) :
    A.b^n * ell P f n (A.σ u) = A.z * ell P f n u := by
  have h := top_linear F cut hn (split_argument P _ (A.units hu))
    (show UnitAt P (P.s (A.b^n)) from P.sec (pow_ne_zero _ A.bn))
  unfold ell
  rw [P.lift (pow_ne_zero _ A.bn)] at h
  rw [←h,change,← A.pi_pow,A.res hu,← A.fixes hu.res,←map_div₀,←map_mul,E,E,←mul_sub,A.fixes hu.res]
  rfl

theorem ell_small (F : Five f) (cut : Cut P f n) (hn : 0<n)
    (ha : Near P a (n+1)) : ell P f n (1-a)=0 := by
  unfold ell
  rw [P.shift (by omega) ha,P.s_one, div_one,change,
    precision F cut (pow_ne_zero _ P.uniform_ne) (P.power n).int ((P.power n).shift hn)
      (by simpa using ha : Near P (1-(1-a)) (n+1)),sub_self]

theorem ell_equal (F : Five f) (cut : Cut P f n) (hn : 0<n)
    (hx : UnitAt P x) (hy : UnitAt P y) (h : Near P (x-y) (n+1)) :
    ell P f n x=ell P f n y := by
  have a : Near P (1-y/x) (n+1) := by
    rw [show 1-y/x=(x-y)/x by field_simp [hx.ne]]
    exact h.div hx
  have b := ell_small F cut hn a
  rw [sub_sub_cancel,(ell_char F cut hn).div hy hx] at b
  exact (sub_eq_zero.mp b).symm

omit [Fact p.Prime] in
theorem decompose (ha : Near P a n) :
    Near P a (n+1) ∨ ∃ u, UnitAt P u ∧ a=P.π^n*u := by
  by_cases h : Near P a (n+1)
  · exact Or.inl h
  have fin : P.v a ≠ ⊤ := fun q => h (by rw [Near,q]; exact le_top)
  let i := (P.v a).untop fin
  have e : (i : WithTop ℤ) = P.v a := WithTop.coe_untop _ fin
  have eq : P.v a = n := by
    unfold Near at h ha
    rw [←e] at h ha ⊢
    norm_cast at h ha ⊢
    omega
  refine Or.inr ⟨a/P.π^n,?_,(mul_div_cancel₀ _ (pow_ne_zero _ P.uniform_ne)).symm⟩
  simp [UnitAt,div_eq_mul_inv,P.v.map_mul,P.v.map_inv,P.v.map_pow,P.uniform,eq]

def blend (P : Place K p) (n : ℕ) (u v : K) := u-(P.π^n*u-1)*v

variable {v : K}

omit [Fact p.Prime] in
theorem blend_eq (P : Place K p) (n : ℕ) (u v : K) :
    1-P.π^n*blend P n u v = (1-P.π^n*u)*(1-P.π^n*v) := by
  unfold blend
  ring

theorem blend_unit (hn : 0<n) (hu : UnitAt P u) (hv : UnitAt P v)
    (h : P.r u + P.r v ≠ 0) :
    UnitAt P (blend P n u v) ∧ P.r (blend P n u v) = P.r u + P.r v := by
  have a := (P.power n).byInt hu.int
  have m := P.v.map_le_sub a.int (show 0 ≤ P.v 1 by simp)
  have t : 0 ≤ P.v ((P.π^n*u-1)*v) := by
    rw [P.v.map_mul]
    exact add_nonneg m hv.int
  have eq : P.r (blend P n u v)=P.r u+P.r v := by
    have z : P.r (P.π^n*u)=0 := (P.ker a.int).mpr (by simpa [Near] using a.lower hn)
    rw [blend,P.sub hu.int t,P.mul m hv.int,P.sub a.int (by simp),z,P.one]
    ring
  exact ⟨UnitAt.of_res (P.v.map_le_sub hu.int t) (by rw [eq]; exact h),eq⟩

theorem ell_deep {A : Action P} (F : Five f) (cut : Cut P f n) (hn : 0<n)
    (E : Eigen A f) (ha : Near P a n) : ell P f n (1-a)=0 := by
  rcases decompose ha with d|⟨u,hu,rfl⟩
  · exact ell_small F cut hn d
  let g := fun r => ell P f n (1-P.π^n*P.s r)
  have ev : ∀ v, UnitAt P v → ell P f n (1-P.π^n*v)=g (P.r v) := by
    intro v hv
    have w : UnitAt P (P.s (P.r v)) := P.sec hv.res
    apply ell_equal F cut hn (((P.power n).byInt hv.int).shift hn)
      (((P.power n).byInt w.int).shift hn)
    rw [show 1-P.π^n*v-(1-P.π^n*P.s (P.r v))=P.π^n*(P.s (P.r v)-v) by ring]
    apply Near.mul (P.power n)
    have l := (P.ker (P.v.map_le_sub w.int hv.int)).mp
      (by rw [P.sub w.int hv.int,P.lift hv.res,sub_self])
    simpa [Near] using l
  have lin : ∀ r s : ZMod p, r≠0 → s≠0 → r+s≠0 → g (r+s)=g r+g s := by
    intro r s rn sn neq
    have v : UnitAt P (P.s r) := P.sec rn
    have w : UnitAt P (P.s s) := P.sec sn
    obtain ⟨hs,eq⟩ := blend_unit hn v w (by rw [P.lift rn,P.lift sn]; exact neq)
    rw [P.lift rn,P.lift sn] at eq
    rw [←eq,←ev _ hs,blend_eq,(ell_char F cut hn).mul
      (((P.power n).byInt v.int).shift hn) (((P.power n).byInt w.int).shift hn)]
  have e := ell_eigen F cut hn E ((P.power n).shift hn)
  rw [map_sub,map_one,A.pi_pow] at e
  have h : g (A.b^n) = A.b^n*g 1 := linear_of_add lin _ (pow_ne_zero _ A.bn)
  have h1 : g 1=ell P f n (1-P.π^n) := by simp [g,P.s_one]
  change A.b^n * g (A.b^n)=_ at e
  rw [h,←h1,←mul_assoc] at e
  have z := (mul_eq_zero.mp (show (A.b^n*A.b^n-A.z)*g 1=0 by
    rw [sub_mul,e,sub_self])).resolve_left (sub_ne_zero.mpr (A.odd _))
  rw [ev _ hu,linear_of_add lin _ hu.res,z,mul_zero]

def cross (g : ZMod p → ZMod p) (x r : ZMod p) :=
  g (r*x)+g (r*(1-x))-g r

def coeff (P : Place K p) (f : K → ZMod p) (n : ℕ) (x : K) :=
  P.r x * ell P f n x + (1-P.r x) * ell P f n (1-x)

theorem formula {A : Action P} (F : Five f) (cut : Cut P f n) (hn : 0<n)
    (E : Eigen A f) (hu : UnitAt P u) (hx : UnitAt P x) (hx1 : UnitAt P (1-x)) :
    f x-f (move (P.π^n*u) x) =
      cross (base P f n) (P.r x) (P.r u) + P.r u * coeff P f n x := by
  have a := (P.power n).byInt hu.int
  have w := (a.byInt hx.int).shift hn
  have l := ell_char F cut hn
  rw [moving F hx.ne hx1.ne (a.shift hn).ne w.ne,
    show P.π^n*u*(1-x)/(1-P.π^n*u*x)=P.π^n*(u*(1-x)/(1-P.π^n*u*x)) by ring,
    mul_assoc (P.π^n) u x,top_value F cut hn (hu.mul hx),top_value F cut hn hu,
    ←mul_assoc (P.π^n) u x,top_value F cut hn ((hu.mul hx1).div w),
    P.res_div (hu.mul hx1).int w, P.shift hn (a.byInt hx.int),div_one,
    l.div (hu.mul hx1) w,ell_deep F cut hn E (a.byInt hx.int),
    P.mul hu.int hx.int,P.mul hu.int hx1.int,P.sub (by simp) hx.int,P.one,
    l.mul hu hx,l.mul hu hx1,cross,coeff]
  ring

theorem move_info {A : Action P} (F : Five f) (cut : Cut P f n) (hn : 0<n)
    (E : Eigen A f) (ha : Near P a n) (hx : UnitAt P x) (hx1 : UnitAt P (1-x)) :
    UnitAt P (move a x) ∧ UnitAt P (1-move a x) ∧ P.r (move a x)=P.r x ∧
    coeff P f n (move a x) = coeff P f n x := by
  have w := (ha.byInt hx.int).shift hn
  have v := ha.shift hn
  have c : 1-move a x = (1-x)/(1-a*x) := by
    unfold move
    exact sub_eq_of_eq_add (by rw [←add_div]; apply (eq_div_iff w.ne).mpr; ring)
  have d : P.r (move a x)=P.r x := by
    rw [move,P.res_div (hx.mul v).int w,P.mul hx.int v.int,P.shift hn ha,
      P.shift hn (ha.byInt hx.int),div_one,mul_one]
  refine ⟨(hx.mul v).div w,by rw [c];exact hx1.div w,d,?_⟩
  have l := ell_char F cut hn
  rw [coeff,d,c,move,l.div (hx.mul v) w,l.div hx1 w,l.mul hx v,
    ell_deep F cut hn E ha,ell_deep F cut hn E (ha.byInt hx.int),
    add_zero,sub_zero,sub_zero,coeff]

omit [Fact p.Prime] in
theorem move_pair (hn : 0<n) (hu : UnitAt P u) (hv : UnitAt P v)
    (hs : UnitAt P (blend P n u v)) (hx : UnitAt P x)
    (hy : UnitAt P (move (P.π^n*u) x)) :
    move (P.π^n*v) (move (P.π^n*u) x) = move (P.π^n*blend P n u v) x := by
  have wx := ((((P.power n).byInt hu.int).byInt hx.int).shift hn).ne
  have wy := ((((P.power n).byInt hv.int).byInt hy.int).shift hn).ne
  have ws := ((((P.power n).byInt hs.int).byInt hx.int).shift hn).ne
  have eq : move (P.π^n*u) x * (1-P.π^n*u*x)= x*(1-P.π^n*u) := div_mul_cancel₀ _ wx
  apply (div_eq_div_iff wy ws).mpr
  unfold blend
  linear_combination (1-P.π^n*v)*eq

theorem cross_lin {A : Action P} (F : Five f) (cut : Cut P f n) (hn : 0<n)
    (E : Eigen A f) (x : ZMod p) (xn : x≠0) (x1 : x≠1) (t : ZMod p) (tn : t≠0) :
    cross (base P f n) x t = t * cross (base P f n) x 1 := by
  apply linear_of_add _ _ tn
  intro r s rn sn rs
  have hx : UnitAt P (P.s x) := P.sec xn
  have hc := hx.compl (by rw [P.lift xn]; exact x1)
  have hr : UnitAt P (P.s r) := P.sec rn
  have hs : UnitAt P (P.s s) := P.sec sn
  obtain ⟨hb,hbr⟩ := blend_unit hn hr hs (by rw [P.lift rn,P.lift sn]; exact rs)
  obtain ⟨hy,hd,eq,cf⟩ := move_info F cut hn E ((P.power n).byInt hr.int) hx hc
  have i := formula F cut hn E hr hx hc
  have j := formula F cut hn E hs hy hd
  have k := formula F cut hn E hb hx hc
  rw [move_pair hn hr hs hb hx hy,eq,cf] at j
  rw [hbr] at k
  rw [P.lift rn,P.lift xn] at i
  rw [P.lift sn,P.lift xn] at j
  rw [P.lift rn,P.lift sn,P.lift xn] at k
  linear_combination i + j - k

theorem linear_of_cross {g : ZMod p → ZMod p}
    (h : ∀ x : ZMod p, x≠0 → x≠1 → ∀ t : ZMod p, t≠0 → cross g x t=t*cross g x 1)
    (s : ZMod p) (hs : s≠0) : g s = s*g 1 := by
  have d : ∀ t : ZMod p, t≠0 → g (s*t)=s*g t+t*(g s-s*g 1) := by
    intro t ht
    have l : ∀ r x : ZMod p, r≠0 → x≠0 → x≠1 →
        (g (s*r)-s*g r)=(g (s*(r*x))-s*g (r*x))+(g (s*(r*(1-x)))-s*g (r*(1-x))) := by
      intro r x rn xn x1
      have e := h x xn x1 (s*r) (mul_ne_zero hs rn)
      have a := h x xn x1 r rn
      unfold cross at *
      rw [mul_assoc s r,mul_assoc s r] at e
      linear_combination s*a-e
    have eq := linear_of_split (g:=fun r => g (s*r)-s*g r) l t ht
    rw [mul_one] at eq
    exact sub_eq_iff_eq_add'.mp eq
  have pow : ∀ k : ℕ, g (s^k) / s^k - g 1 = k * (g s/s-g 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',d _ (pow_ne_zero _ hs),Nat.cast_succ,add_mul,←ih]
      field_simp [hs]
      ring
  have m := pow (p-1)
  rw [ZMod.pow_card_sub_one_eq_one hs,div_one,sub_self,Nat.cast_sub (Fact.out : p.Prime).pos,
    ZMod.natCast_self,Nat.cast_one,zero_sub,neg_one_mul,eq_neg_iff_add_eq_zero,
    zero_add,sub_eq_zero] at m
  exact (div_eq_iff hs).mp m |>.trans (mul_comm _ _)

theorem top_shape {A : Action P} (F : Five f) (cut : Cut P f n) (hn : 0<n)
    (E : Eigen A f) (hu : UnitAt P u) :
    f (P.π^n*u) = P.r u * (f (P.π^n) + ell P f n u) := by
  rw [top_value F cut hn hu,linear_of_cross (cross_lin F cut hn E) _ hu.res]
  simp [base,P.s_one,mul_add]

theorem top_weight {A : Action P} (F : Five f) (cut : Cut P f n) (hn : 0<n)
    (E : Eigen A f) : A.b^n * f (P.π^n)=A.z*f (P.π^n) := by
  have e := E (P.π^n)
  have nb := pow_ne_zero n A.bn
  rw [A.pi_pow,top_shape F cut hn E (P.sec nb),P.lift nb,(ell_char F cut hn).sec nb,add_zero] at e
  exact e

#print axioms top_shape
#print axioms ell_deep
#print axioms top_weight
end
end Proofs.Beal.VariableSplitFiltrationResidue
