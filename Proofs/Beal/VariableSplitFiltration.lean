module

public import Proofs.Beal.VariableSplitFiltrationStep
import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic

/-! # A finite alternating expression for a local five-term function

The filtration terminates at depth zero. The coefficients of the first
characters can be prescribed, one graded digit for each depth 1 through p.
The additional cutoff lemma handles an exceptional kernel condition at 2p.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltration
open VariableSplitFiltrationTop VariableSplitFiltrationResidue VariableSplitFiltrationStep
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 3300

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
variable {P : Place K p} {A : Action P} {x u : K} {n : ℕ} {f g : K → ZMod p}

theorem ordinary (F : Five f) (cut : Cut P f 0) (E : Eigen A f)
    (hx : UnitAt P x) (hc : UnitAt P (1-x)) : f x=0 := by
  have h := (A.units hx).same hx (A.res hx)
  have e := precision F cut hx.ne hx.int hc (show Near P (1-A.σ x/x) (0+1) from h)
  rw [mul_div_cancel₀ _ hx.ne,E] at e
  have nz : A.z-1≠0 := sub_ne_zero.mpr (by simpa using (A.odd 1).symm)
  exact (mul_eq_zero.mp (show (A.z-1)*f x=0 by rw [sub_mul,e,one_mul,sub_self])).resolve_left nz

theorem integral (F : Five f) (cut : Cut P f 0) (E : Eigen A f)
    (hx : 0 ≤ P.v x) : f x=0 := by
  by_cases h : P.r x=0
  · exact cut (by simpa [Near] using (P.ker hx).mp h)
  have v := UnitAt.of_res hx h
  by_cases c : P.r x=1
  · have i := P.v.map_le_sub (show 0≤P.v 1 by simp) hx
    have t := (P.ker i).mp (by rw [P.sub (by simp) hx,P.one,c,sub_self])
    have a := cut (x:=1-x) (by simpa [Near] using t)
    rwa [F.comp,neg_eq_zero] at a
  exact ordinary F cut E v (v.compl c)

theorem at_zero (F : Five f) (cut : Cut P f 0) (E : Eigen A f) (x : K) : f x=0 := by
  by_cases h : 0≤P.v x
  · exact integral F cut E h
  have ne : x≠0 := by
    intro e
    exact h (by simp [e])
  have a : 0≤P.v x⁻¹ := by
    rw [P.v.map_inv]
    have e := WithTop.coe_untop (P.v x) (P.v.ne_top_iff.mpr ne)
    rw [←e] at h ⊢
    norm_cast at h ⊢
    omega
  have t := integral F cut E a
  rwa [F.inv ne,neg_eq_zero] at t

/-- A degree-wise system of lifts for the prime residue digits. -/
def Digits (A : Action P) (d : ℕ → K → ZMod p) : Prop :=
  ∀ n, 0<n → n≤p → Digit A n (d n)

variable {d : ℕ → K → ZMod p}

theorem exterior (F : Five f) (cut : Cut P f n) (E : Eigen A f)
    (nz : A.z ≠ A.b) (D : Digits A d) (le : n≤p) :
    ∃ M : ℕ → K → ZMod p, (∀ i, Character (M i)) ∧
      ∀ x : K, f x=∑ i ∈ Finset.range n, wedge (d (i+1)) (M i) x := by
  induction n generalizing f with
  | zero =>
    exact ⟨fun _ _ => 0,fun _ _ _ _ _ => (zero_add _).symm,
      fun x => by simpa using at_zero F cut E x⟩
  | succ n ih =>
    obtain ⟨m,mc,F',E',cut'⟩ := step F cut (by omega) le E nz (D (n+1) (by omega) le)
    obtain ⟨M,hm,t⟩ := ih F' cut' E' (by omega)
    refine ⟨fun i => if i=n then m else M i,?_,?_⟩
    · intro i
      dsimp only
      split
      · exact mc
      · exact hm i
    · intro x
      dsimp only
      rw [Finset.sum_range_succ,ite_eq_left rfl]
      have e := t x
      rw [sub_eq_iff_eq_add.mp e]
      congr 1
      exact Finset.sum_congr rfl (by
        intro i hi
        rw [ite_eq_right (ne_of_lt (Finset.mem_range.mp hi))])

/-- In particular every linear combination killing alternating boundaries kills f. -/
theorem boundary_zero (F : Five f) (cut : Cut P f p) (E : Eigen A f)
    (nz : A.z ≠ A.b) (D : Digits A d) {I : Type*} (s : Finset I)
    (x : I → K) (c : I → ZMod p)
    (zero : ∀ L M : K → ZMod p, Character L → Character M →
      ∑ i ∈ s, c i * wedge L M (x i)=0) :
    ∑ i ∈ s, c i * f (x i)=0 := by
  obtain ⟨M,hm,ev⟩ := exterior F cut E nz D le_rfl
  simp_rw [ev,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun i hi =>
    zero _ _ (D (i+1) (by omega) (Finset.mem_range.mp hi)).char (hm i))

omit [Fact p.Prime] in
theorem unit_pow (hu : UnitAt P u) (k : ℕ) : UnitAt P (u^k) := by
  simp [UnitAt,P.v.map_pow,show P.v u=0 from hu]

theorem char_pow (h : UnitChar P g) (hu : UnitAt P u) (k : ℕ) :
    g (u^k)=k*g u := by
  induction k with
  | zero => simp [h.one]
  | succ k ih => rw [pow_succ,h.mul (unit_pow hu _) hu,ih,Nat.cast_succ,add_mul,one_mul]

/-- At 2p one only needs vanishing on the kernel of a character of
weight z/b. The top variation has weight z/b². -/
theorem twice (F : Five f) (cut : Cut P f (2*p)) (E : Eigen A f)
    (bn : A.b ≠ 1) (h : UnitChar P g)
    (w : ∀ {x}, UnitAt P x → A.b*g (A.σ x)=A.z*g x)
    (ker : ∀ {x}, UnitAt P x → g x=0 → f (P.π^(2*p)*x)=0)
    (hu : UnitAt P u) : f (P.π^(2*p)*u)=0 := by
  have hn : 0<2*p := Nat.mul_pos (by decide) (Fact.out : p.Prime).pos
  have l := ell_char F cut hn
  have hz : f (P.π^(2*p))=0 := by
    simpa using ker (show UnitAt P 1 from P.v.map_one) h.one
  have lk : ∀ {x}, UnitAt P x → g x=0 → ell P f (2*p) x=0 := by
    intro x hx ex
    have e := ker hx ex
    rw [top_shape F cut hn E hx,hz,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_left hx.res
  let k := (A.z/A.b).val
  have ke : A.b*(k:ZMod p)=A.z := by
    rw [show (k:ZMod p)=A.z/A.b from ZMod.natCast_zmod_val _,mul_div_cancel₀ _ A.bn]
  have gi : g (A.σ u/u^k)=0 := by
    rw [h.div (A.units hu) (unit_pow hu _),char_pow h hu]
    apply mul_left_cancel₀ A.bn
    rw [mul_zero,mul_sub,←mul_assoc,ke,w hu,sub_self]
  have e := lk ((A.units hu).div (unit_pow hu _)) gi
  rw [l.div (A.units hu) (unit_pow hu _),char_pow l hu,sub_eq_zero] at e
  have a := ell_eigen F cut hn E hu
  rw [e,show A.b^(2*p)=A.b*A.b by rw [Nat.mul_comm,pow_mul,ZMod.pow_card,sq],mul_assoc,←mul_assoc A.b (k:ZMod p),ke] at a
  have zn : A.z≠0 := by simpa using (A.odd 0).symm
  have b := (mul_eq_zero.mp (show (A.b-1)*(A.z*ell P f (2*p) u)=0 by
    rw [sub_mul,one_mul,a,sub_self])).resolve_left (sub_ne_zero.mpr bn)
  rw [top_shape F cut hn E hu,hz,(mul_eq_zero.mp b).resolve_left zn,add_zero,mul_zero]

theorem cutoff (F : Five f) (cut : Cut P f (2*p)) (E : Eigen A f)
    (bn : A.b ≠ 1) (h : UnitChar P g)
    (w : ∀ {x}, UnitAt P x → A.b*g (A.σ x)=A.z*g x)
    (ker : ∀ {x}, UnitAt P x → g x=0 → f (P.π^(2*p)*x)=0)
    (band : ∀ i : ℕ, p < i → i < 2*p → ∀ {u}, UnitAt P u → f (P.π^i*u)=0) :
    Cut P f p := by
  have aux : ∀ k i : ℕ, p < i → 2*p+1 ≤ i+k → ∀ x, Near P x i → f x=0 := by
    intro k
    induction k with
    | zero =>
      intro i _ le x hx
      exact cut (hx.lower (by omega))
    | succ k ih =>
      intro i p0 le x hx
      by_cases e : 2*p < i
      · exact cut (hx.lower e)
      rcases decompose hx with d|⟨u,hu,rfl⟩
      · exact ih (i+1) (by omega) (by omega) x d
      by_cases eq : i=2*p
      · subst i
        exact twice F cut E bn h w ker hu
      exact band i p0 (by omega) hu
  exact fun _ hx => aux p (p+1) (by omega) (by omega) _ hx


/-- The raw five-term relation on the punctured line. -/
def Relation (f : K → ZMod p) : Prop :=
  ∀ {x y : K}, x≠0 → 1-x≠0 → y≠0 → 1-y≠0 → x≠y →
    f x-f y + f (y/x)-f (y*(1-x)/(x*(1-y))) + f ((1-x)/(1-y))=0

variable {y : K}

theorem inversion_sum (r : Relation f) (hx : x≠0) (hc : 1-x≠0)
    (hy : y≠0) (hd : 1-y≠0) (ne : x≠y) :
    (f x+f x⁻¹)-(f y+f y⁻¹)+(f (y/x)+f (x/y))=0 := by
  have ix : 1-x⁻¹≠0 := by
    rw [show 1-x⁻¹=-(1-x)/x by field_simp;ring]
    exact div_ne_zero (neg_ne_zero.mpr hc) hx
  have iy : 1-y⁻¹≠0 := by
    rw [show 1-y⁻¹=-(1-y)/y by field_simp;ring]
    exact div_ne_zero (neg_ne_zero.mpr hd) hy
  have t := r (inv_ne_zero hx) ix (inv_ne_zero hy) iy (fun e => ne (inv_injective e))
  rw [inv_div_inv,show y⁻¹*(1-x⁻¹)/(x⁻¹*(1-y⁻¹))=(1-x)/(1-y) by
    rw [div_eq_div_iff (mul_ne_zero (inv_ne_zero hx) iy) hd]
    field_simp;ring,show (1-x⁻¹)/(1-y⁻¹)=y*(1-x)/(x*(1-y)) by
    rw [div_eq_div_iff iy (mul_ne_zero hx hd)]
    field_simp;ring] at t
  linear_combination r hx hc hy hd ne + t

theorem reciprocal (A : Action P) (r : Relation f) (o : f 1=0) (hx : x≠0) :
    f x⁻¹ = -f x := by
  by_cases eq : 1=x
  · rw [←eq,inv_one,o,neg_zero]
  obtain ⟨a,ha,hb,hd⟩ : ∃ a : K, a≠0 ∧ 1-a≠0 ∧ 1-a*x≠0 := by
    have u := ((P.power 1).shift (by decide)).ne
    rw [pow_one] at u
    by_cases h : 1-P.π*x=0
    · refine ⟨P.π^2,pow_ne_zero _ P.uniform_ne,((P.power 2).shift (by decide)).ne,?_⟩
      rw [sq,mul_assoc,←sub_eq_zero.mp h,mul_one]
      exact u
    exact ⟨P.π,P.uniform_ne,u,h⟩
  have ne : a≠a*x := fun e => eq (mul_left_cancel₀ ha (by rw [mul_one];exact e))
  have t := inversion_sum r ha hb (mul_ne_zero ha hx) hd ne
  have s := inversion_sum r (mul_ne_zero ha hx) hd ha hb ne.symm
  have w : 2*(f x⁻¹+f x)=0 := by
    rw [mul_div_cancel_left₀ _ ha,show a/(a*x)=x⁻¹ by field_simp] at t s
    linear_combination t+s
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp w).resolve_left (two_ne A))

theorem constant (A : Action P) (r : Relation f) (o : f 1=0)
    (hx : x≠0) (hc : 1-x≠0) (hy : y≠0) (hd : 1-y≠0) :
    f x+f (1-x)=f y+f (1-y) := by
  by_cases ne : x=y
  · rw [ne]
  have t := r hc (by simpa using hx) hd (by simpa using hy)
    (fun e => ne (sub_right_injective e))
  rw [sub_sub_cancel,sub_sub_cancel,
    show (1-y)/(1-x)=((1-x)/(1-y))⁻¹ by rw [inv_div],
    show (1-y)*x/((1-x)*y)=(y*(1-x)/(x*(1-y)))⁻¹ by
      rw [inv_div,mul_comm x,mul_comm y],
    show x/y=(y/x)⁻¹ by rw [inv_div],
    reciprocal A r o (div_ne_zero hc hd),reciprocal A r o
      (div_ne_zero (mul_ne_zero hy hc) (mul_ne_zero hx hd)),reciprocal A r o (div_ne_zero hy hx)] at t
  linear_combination r hx hc hy hd ne + t

theorem complement (r : Relation f) (z : f 0=0) (o : f 1=0) (E : Eigen A f) (x : K) :
    f (1-x)= -f x := by
  by_cases hx : x=0
  · simp [hx,z,o]
  by_cases hc : 1-x=0
  · rw [hc,←sub_eq_zero.mp hc,z,o,neg_zero]
  have t := constant A r o hx hc (show A.σ x ≠ 0 from (map_ne_zero A.σ).mpr hx)
    (show 1-A.σ x≠0 by rw [←map_one A.σ,←map_sub];exact (map_ne_zero A.σ).mpr hc)
  rw [show 1-A.σ x=A.σ (1-x) by rw [map_sub,map_one],E,E,←mul_add] at t
  have nz : A.z-1≠0 := sub_ne_zero.mpr (by simpa using (A.odd 1).symm)
  have k := (mul_eq_zero.mp (show (A.z-1)*(f x+f (1-x))=0 by
    rw [sub_mul,one_mul,←t,sub_self])).resolve_left nz
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm];exact k)

theorem five (r : Relation f) (z : f 0=0) (o : f 1=0) (E : Eigen A f) : Five f where
  zero := z
  one := o
  inv := reciprocal A r o
  comp := complement r z o E
  diff := by
    intro x y hx hc hy hd
    by_cases ne : x=y
    · simp [ne,z]
    have e := r hx hc hy hd ne
    rw [show (x-y)/x=1-y/x by field_simp,
      show (x-y)/(1-y)=1-(1-x)/(1-y) by field_simp;ring,
      show (x-y)/(x*(1-y))=1-y*(1-x)/(x*(1-y)) by field_simp;ring,
      complement r z o E,complement r z o E,complement r z o E]
    linear_combination e

#print axioms five
#print axioms exterior
#print axioms boundary_zero
#print axioms cutoff
end
end Proofs.Beal.VariableSplitFiltration
