module

public import Proofs.Beal.VariableSplitFiltrationResidue
import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic

/-! # Removing a graded term by an alternating boundary

An additive character recording the unit digit at the current depth is
the only new local input. The second character is constructed from
the top variation and the valuation itself.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationStep
open VariableSplitFiltrationTop VariableSplitFiltrationResidue
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 3300

variable {K : Type*} [Field K] {p : ℕ}
variable {P : Place K p} {x y a u t : K} {n : ℕ} {f g L M : K → ZMod p}

/-- A multiplicative-to-additive character. Values at zero play no role. -/
def Character (L : K → ZMod p) : Prop :=
  ∀ {x y}, x ≠ 0 → y ≠ 0 → L (x*y) = L x+L y

theorem Character.one (l : Character L) : L 1=0 := by
  simpa using l (x:=1) (y:=1) one_ne_zero one_ne_zero

theorem Character.div (l : Character L) (hx : x≠0) (hy : y≠0) :
    L (x/y)=L x-L y := by
  apply eq_sub_iff_add_eq.mpr
  rw [←l (div_ne_zero hx hy) hy, div_mul_cancel₀ _ hy]

theorem Character.inv (l : Character L) (hx : x≠0) : L x⁻¹ = -L x := by
  simpa [l.one] using l.div one_ne_zero hx

/-- The alternating expression evaluated against a Steinberg symbol. -/
def wedge (L M : K → ZMod p) (x : K) := L x * M (1-x) - L (1-x) * M x

theorem wedge_zero (l : Character L) (m : Character M) : wedge L M 0=0 := by
  simp [wedge,l.one,m.one]

theorem wedge_one (l : Character L) (m : Character M) : wedge L M 1=0 := by
  simp [wedge,l.one,m.one]

theorem wedge_diff (l : Character L) (m : Character M)
    (hx : x≠0) (hc : 1-x≠0) (hy : y≠0) (hd : 1-y≠0) :
    wedge L M x-wedge L M y = wedge L M ((x-y)/x)+wedge L M ((x-y)/(1-y))
      -wedge L M ((x-y)/(x*(1-y))) := by
  by_cases h : x=y
  · simp [h,wedge_zero l m]
  have e := sub_ne_zero.mpr h
  have a : 1-(x-y)/x=y/x := by field_simp;ring
  have b : 1-(x-y)/(1-y)=(1-x)/(1-y) := by field_simp;ring
  have c : 1-(x-y)/(x*(1-y))=y*(1-x)/(x*(1-y)) := by field_simp;ring
  have q := mul_ne_zero hx hd
  have r := mul_ne_zero hy hc
  unfold wedge
  rw [a,b,c,l.div e hx,m.div e hx,l.div hy hx,m.div hy hx,l.div e hd,m.div e hd,
      l.div hc hd,m.div hc hd,l.div e q,m.div e q,l.div r q,m.div r q,
      l hx hd,m hx hd,l hy hc,m hy hc]
  ring

variable [Fact p.Prime] {A : Action P}

theorem two_ne (A : Action P) : (2 : ZMod p) ≠ 0 := by
  intro h
  have dv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have e : p=2 := le_antisymm (Nat.le_of_dvd (by decide) dv) (Fact.out : p.Prime).two_le
  subst p
  exact A.odd A.z (by rw [←sq];exact ZMod.pow_card _)

theorem Character.neg (l : Character L) (hp : (2 : ZMod p) ≠ 0)
    (hx : x≠0) : L (-x)=L x := by
  have q := l (x:=-1) (y:=-1) (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
  rw [neg_mul_neg,one_mul,l.one,←two_mul] at q
  have t := (mul_eq_zero.mp q.symm).resolve_left hp
  simpa [t] using l (x:=-1) (neg_ne_zero.mpr one_ne_zero) hx

theorem wedge_five (hp : (2 : ZMod p) ≠ 0)
    (l : Character L) (m : Character M) : Five (wedge L M) where
  zero := wedge_zero l m
  one := wedge_one l m
  comp x := by simp [wedge]
  diff := wedge_diff l m
  inv := by
    intro x hx
    by_cases eq : 1-x=0
    · rw [←sub_eq_zero.mp eq,inv_one,wedge_one l m,neg_zero]
    have t : 1-x⁻¹ = -((1-x)/x) := by field_simp;ring
    unfold wedge
    rw [t,l.neg hp (div_ne_zero eq hx),m.neg hp (div_ne_zero eq hx),l.div eq hx,
      m.div eq hx,l.inv hx,m.inv hx]
    ring

theorem five_sub (F : Five f) (G : Five g) : Five (fun a => f a-g a) where
  zero := by rw [F.zero,G.zero,sub_zero]
  one := by rw [F.one,G.one,sub_zero]
  inv := by intro x h;rw [F.inv h,G.inv h];ring
  comp := by intro x;rw [F.comp,G.comp];ring
  diff := by
    intro x y hx hc hy hd
    linear_combination F.diff hx hc hy hd - G.diff hx hc hy hd

omit [Fact p.Prime] in
/-- Powers of the chosen uniformizer coordinatize the value group. -/
theorem value (P : Place K p) (k : ℤ) : P.v (P.π^k)=(k:WithTop ℤ) := by
  cases k with
  | ofNat n => simp [P.v.map_pow,P.uniform]
  | negSucc n => rw [zpow_negSucc];simp [P.v.map_inv,P.v.map_pow,P.uniform,Int.negSucc_eq]

omit [Fact p.Prime] in
theorem factor (P : Place K p) (h : x≠0) : ∃ (k : ℤ) (v : K), UnitAt P v ∧ x=P.π^k*v := by
  let k := (P.v x).untop (P.v.ne_top_iff.mpr h)
  have e : (k:WithTop ℤ)=P.v x := WithTop.coe_untop _ _
  refine ⟨k,x/P.π^k,?_,(mul_div_cancel₀ _ (zpow_ne_zero _ P.uniform_ne)).symm⟩
  rw [UnitAt,div_eq_mul_inv,P.v.map_mul,P.v.map_inv,value,←e]
  norm_cast
  simp

def extend (P : Place K p) (L : K → ZMod p) (c : ZMod p) (x : K) :=
  let k := (P.v x).untopD 0
  L (x/P.π^k) + k*c

theorem extend_val (L : K → ZMod p) (c : ZMod p) (k : ℤ) (hu : UnitAt P u) :
    extend P L c (P.π^k*u) = L u + k*c := by
  unfold extend
  simp [P.v.map_mul,value,show P.v u=0 from hu,zpow_ne_zero _ P.uniform_ne]

theorem extend_nat (L : K → ZMod p) (c : ZMod p) (n : ℕ) (hu : UnitAt P u) :
    extend P L c (P.π^n*u) = L u + n*c := by
  simpa using extend_val L c (n:ℤ) hu

theorem extend_unit (L : K → ZMod p) (c : ZMod p) (hu : UnitAt P u) :
    extend P L c u = L u := by
  simpa using extend_val L c (0:ℤ) hu

theorem extend_character (l : UnitChar P L) (c : ZMod p) : Character (extend P L c) := by
  intro x y hx hy
  obtain ⟨i,u,hu,rfl⟩ := factor P hx
  obtain ⟨j,v,hv,rfl⟩ := factor P hy
  rw [mul_mul_mul_comm,←zpow_add₀ P.uniform_ne,extend_val _ _ _ (hu.mul hv),
    extend_val _ _ _ hu,extend_val _ _ _ hv,l.mul hu hv,Int.cast_add]
  ring

theorem Character.zpow (l : Character L) (hx : x ≠ 0) (k : ℤ) :
    L (x^k) = k * L x := by
  have e : ∀ n : ℕ, L (x^n) = n * L x := by
    intro n
    induction n with
    | zero => simp [l.one]
    | succ n ih => rw [pow_succ,l (pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]
  cases k with
  | ofNat n => simp [e]
  | negSucc n => simp [zpow_negSucc,l.inv (pow_ne_zero _ hx),e];ring

theorem extend_weight (l : UnitChar P L)
    (ev : ∀ {u}, UnitAt P u → A.b^n * L (A.σ u) = A.z*L u)
    {c : ZMod p} (ce : A.b^n*c=A.z*c) (hx : x≠0) :
    A.b^n * extend P L c (A.σ x) = A.z * extend P L c x := by
  obtain ⟨k,v,hv,rfl⟩ := factor P hx
  have d : Character (extend P L c) := extend_character l c
  have w : UnitAt P (P.s A.b) := P.sec A.bn
  rw [map_mul,map_zpow₀,A.pi,mul_zpow, mul_right_comm,d (mul_ne_zero
    (zpow_ne_zero _ P.uniform_ne) (A.units hv).ne) (zpow_ne_zero _ w.ne),
    d.zpow w.ne,extend_unit _ _ w,l.sec A.bn,extend_val _ _ _ hv,
    extend_val _ _ _ (A.units hv)]
  linear_combination ev hv + k*ce

/-- A character of weight n lifting the digit on U_n/U_{n+1}. -/
structure Digit (A : Action P) (n : ℕ) (L : K → ZMod p) : Prop where
  char : Character L
  weight : ∀ {x}, x ≠ 0 → L (A.σ x) = A.b^n * L x
  top : ∀ {u}, UnitAt P u → L (1-P.π^n*u) = -P.r u
  deep : ∀ {a}, Near P a (n+1) → L (1-a)=0

theorem wedge_eigen (d : Digit A n L) (m : Character M)
    (ev : ∀ {x}, x≠0 → A.b^n*M (A.σ x) = A.z*M x) :
    Eigen A (wedge L M) := by
  intro x
  by_cases hx : x=0
  · rw [hx,map_zero,wedge_zero d.char m,mul_zero]
  by_cases hc : 1-x=0
  · rw [←sub_eq_zero.mp hc,map_one,wedge_one d.char m,mul_zero]
  unfold wedge
  rw [show 1-A.σ x=A.σ (1-x) by rw [map_sub,map_one],d.weight hx,d.weight hc]
  linear_combination L x * ev hc - L (1-x) * ev hx

theorem correction (F : Five f) (cut : Cut P f n) (hn : 0<n) (np : n≤p)
    (E : Eigen A f) (nz : A.z≠A.b) :
    ∃ c : ZMod p, n*c=f (P.π^n) ∧ A.b^n*c=A.z*c := by
  have w := top_weight F cut hn E
  by_cases np' : n=p
  · subst n
    rw [ZMod.pow_card] at w
    have eq := (mul_eq_zero.mp (show (A.z-A.b)*f (P.π^p)=0 by
      rw [sub_mul,w,sub_self])).resolve_left (sub_ne_zero.mpr nz)
    exact ⟨0,by rw [mul_zero,eq],by rw [mul_zero,mul_zero]⟩
  have a : (n:ZMod p) ≠ 0 := by
    intro h
    exact np' (le_antisymm np (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff _ _).mp h)))
  refine ⟨f (P.π^n)/n,mul_div_cancel₀ _ a,?_⟩
  rw [←mul_div_assoc,←mul_div_assoc,w]

theorem step (F : Five f) (cut : Cut P f n) (hn : 0<n) (np : n≤p)
    (E : Eigen A f) (nz : A.z≠A.b) (d : Digit A n L) :
    ∃ M : K → ZMod p, Character M ∧ Five (fun x => f x-wedge L M x) ∧
      Eigen A (fun x => f x-wedge L M x) ∧ Cut P (fun x => f x-wedge L M x) (n-1) := by
  have l := ell_char F cut hn
  obtain ⟨c,ce,cw⟩ := correction F cut hn np E nz
  let M := extend P (ell P f n) c
  have m : Character M := extend_character l c
  have wg : Eigen A (wedge L M) :=
    wedge_eigen d m (fun hx => extend_weight l (fun hu => ell_eigen F cut hn E hu) cw hx)
  refine ⟨M,m,five_sub F (wedge_five (two_ne A) d.char m),?_,?_⟩
  · intro x
    dsimp only
    rw [E,wg,mul_sub]
  · intro a ha
    dsimp only
    rw [Nat.sub_add_cancel hn] at ha
    have h : M (1-a)=0 := (extend_unit _ _ (ha.shift hn)).trans (ell_deep F cut hn E ha)
    rcases decompose ha with b|⟨u,hu,rfl⟩
    · rw [cut b,wedge,d.deep b,h]
      ring
    · have e : M (P.π^n*u)=ell P f n u + n*c := extend_nat _ _ _ hu
      rw [top_shape F cut hn E hu,wedge,d.top hu,h,e,ce]
      ring

#print axioms wedge_five
#print axioms step
end
end Proofs.Beal.VariableSplitFiltrationStep
