module

public import Proofs.Beal.VariableSplitFiltrationPower
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-! # Separating each surviving principal-unit digit

A nonzero class at depth n is separated on U_1/U_{n+1} by linear
duality. The resulting character extends by zero on the Teichmüller
representatives and on the uniformizer.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationDual
open VariableSplitFiltrationTop VariableSplitFiltrationResidue
  VariableSplitFiltrationStep VariableSplitFiltrationPower
noncomputable section
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] {p n : ℕ} {P : Place K p} {x y : K}

theorem product (h : Near P (1-x) n) (k : Near P (1-y) n)
    (hu : UnitAt P y) : Near P (1-x*y) n := by
  rw [show 1-x*y=(1-x)*y+(1-y) by ring]
  exact add (h.byInt hu.int) k

theorem inverse (h : Near P (1-x) n) (hu : UnitAt P x) :
    Near P (1-x⁻¹) n := by
  rw [show 1-x⁻¹= - (1-x)/x by field_simp [hu.ne];ring]
  exact (neg h).div hu

def group (P : Place K p) : Subgroup Kˣ where
  carrier := {x | Principal P (x:K)}
  one_mem' := by simp [Principal,Near]
  mul_mem' := by
    intro a b x y
    exact product x y (Principal.unit y)
  inv_mem' := by
    intro a x
    change Principal P ((a⁻¹ : Kˣ) : K)
    rw [Units.val_inv_eq_inv_val]
    exact inverse x (Principal.unit x)

abbrev val (P : Place K p) (x : group P) : K := x.val.val

theorem principal (x : group P) : Principal P (val P x) := x.property

def levels (P : Place K p) (n : ℕ) : Subgroup (group P) where
  carrier := {x | Near P (1-val P x) (n+1)}
  one_mem' := by
    change Near P (1-1) (n+1)
    simp [Near]
  mul_mem' := by
    intro a b x y
    exact product x y (principal b).unit
  inv_mem' := by
    intro a x
    change Near P (1-((a.val⁻¹:Kˣ):K)) (n+1)
    rw [Units.val_inv_eq_inv_val]
    exact inverse x (principal a).unit

def member (h : Principal P x) : group P := ⟨Units.mk0 x h.unit.ne,h⟩

theorem exact_depth (P : Place K p) (n : ℕ) : ¬ Near P (P.π^n) (n+1) := by
  simp [Near,P.v.map_pow,P.uniform]
  norm_cast
  omega

theorem first (P : Place K p) (hn : 0<n) : Principal P (1-P.π^n) := by
  simpa [Principal] using (P.power n).lower hn

variable [Fact p.Prime]

theorem choose_dual {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (x : V) (ne : x≠0) : ∃ L : V →+ ZMod p, L x=1 := by
  obtain ⟨f,e⟩ := Module.Projective.exists_dual_eq_one (ZMod p) ne
  exact ⟨f.toAddMonoidHom,e⟩

theorem separate {G : Type*} [CommGroup G] (S : Subgroup G) (q : ∀ a : G, a^p ∈ S)
    {a : G} (ne : a∉S) :
    ∃ L : G → ZMod p, (∀ a b, L (a*b)=L a+L b) ∧ (∀ u∈S, L u=0) ∧ L a=1 := by
  let H : AddSubgroup (Additive G) := S.toAddSubgroup
  let _ : Module (ZMod p) (Additive G ⧸ H) :=
    QuotientAddGroup.zmodModule (H:=H) (n:=p) (fun x => q x.toMul)
  let T := QuotientAddGroup.mk' H
  have nz : T (Additive.ofMul a)≠0 := fun h => ne ((QuotientAddGroup.eq_zero_iff _).mp h)
  obtain ⟨L,eq⟩ := choose_dual (p:=p) _ nz
  refine ⟨fun x => L (T (Additive.ofMul x)),?_,?_,eq⟩
  · intro x y
    exact map_add (L.comp T) (Additive.ofMul x) (Additive.ofMul y)
  · intro x hx
    have e : T (Additive.ofMul x)=0 := (QuotientAddGroup.eq_zero_iff _).mpr hx
    exact (congrArg L e).trans (map_zero L)

theorem on_principal (ram : P.π^(p-1)= -(p:K)) (hn : 0<n) (np : n≤p) :
    ∃ L : group P → ZMod p, (∀ a b, L (a*b)=L a+L b) ∧
      (∀ u∈levels P n, L u=0) ∧ L (member (first P hn))=1 := by
  refine separate _ ?_ ?_
  · intro a
    change Near P (1-val P (a^p)) (n+1)
    rw [show val P (a^p)=(val P a)^p by simp [val]]
    exact (principal_power ram (principal a)).lower (by omega)
  · change ¬ Near P (1-(1-P.π^n)) (n+1)
    rw [sub_sub_cancel]
    exact exact_depth P n

def evaluate (L : group P → ZMod p) (x : K) : ZMod p := by
  classical
  exact if h : UnitAt P x then L (member (split_argument P x h)) else 0

theorem on_units (L : group P → ZMod p) (h : UnitAt P x) :
    evaluate L x=L (member (split_argument P x h)) := by
  simp [evaluate,h]

theorem on_group (L : group P → ZMod p) (h : Principal P x) :
    evaluate L x=L (member h) := by
  rw [on_units L h.unit]
  apply congrArg L
  apply Subtype.ext
  apply Units.ext
  change x/P.s (P.r x) = x
  rw [h.res,P.s_one,div_one]

theorem on_mul (L : group P → ZMod p) (mul : ∀ a b, L (a*b)=L a+L b) :
    UnitChar P (evaluate L) := by
  constructor
  · intro x y hx hy
    rw [on_units _ (hx.mul hy),on_units _ hx,on_units _ hy,←mul]
    apply congrArg L
    apply Subtype.ext
    apply Units.ext
    change x*y / P.s (P.r (x*y)) = x/P.s (P.r x) * (y/P.s (P.r y))
    rw [P.mul hx.int hy.int,P.s_mul hx.res hy.res,div_mul_div_comm]
  · intro x hx
    have one : L 1=0 := by simpa using mul 1 1
    rw [on_units _ (P.sec hx),←one]
    apply congrArg L
    apply Subtype.ext
    apply Units.ext
    change P.s x/P.s (P.r (P.s x)) = 1
    rw [P.lift hx,div_self (UnitAt.ne (P.sec hx))]

theorem raw (ram : P.π^(p-1)= -(p:K)) (hn : 0<n) (np : n≤p) :
    ∃ L : K → ZMod p, Character L ∧
      (∀ {x}, Near P (1-x) (n+1) → L x=0) ∧ L (1-P.π^n)=1 := by
  obtain ⟨L,mul,z,t⟩ := on_principal ram hn np
  refine ⟨extend P (evaluate L) 0,extend_character (on_mul L mul) 0,?_,?_⟩
  · intro x hx
    have h : Principal P x := hx.lower (by omega)
    rw [extend_unit _ _ h.unit,on_group L h]
    exact z _ hx
  · rw [extend_unit _ _ (first P hn).unit,on_group L (first P hn)]
    exact t

theorem graded {L : K → ZMod p} (l : Character L) (hn : 0<n)
    (z : ∀ {x}, Near P (1-x) (n+1) → L x=0) (t : L (1-P.π^n)=1) (h : UnitAt P x) :
    L (1-P.π^n*x)=P.r x := by
  let g := fun r => L (1-P.π^n*P.s r)
  have ev : ∀ v, UnitAt P v → L (1-P.π^n*v)=g (P.r v) := by
    intro v hv
    have hw : UnitAt P (P.s (P.r v)) := P.sec hv.res
    have a := ((P.power n).byInt hv.int).shift hn
    have b := ((P.power n).byInt hw.int).shift hn
    apply sub_eq_zero.mp
    change L _-L (1-P.π^n*P.s (P.r v))=0
    rw [←l.div a.ne b.ne]
    apply z
    apply Near.one_ratio _ b
    rw [←mul_sub]
    apply Near.mul (P.power n)
    have hker := (P.ker (P.v.map_le_sub hv.int hw.int)).mp
      (by rw [P.sub hv.int hw.int,P.lift hv.res,sub_self])
    simpa [Near] using hker
  have lin : ∀ r s : ZMod p, r≠0 → s≠0 → r+s≠0 → g (r+s)=g r+g s := by
    intro r s rn sn ne
    have v : UnitAt P (P.s r) := P.sec rn
    have w : UnitAt P (P.s s) := P.sec sn
    obtain ⟨hs,eq⟩ := blend_unit hn v w (by rw [P.lift rn,P.lift sn]; exact ne)
    rw [P.lift rn,P.lift sn] at eq
    rw [←eq,←ev _ hs,blend_eq,l (((P.power n).byInt v.int).shift hn).ne
      (((P.power n).byInt w.int).shift hn).ne]
  rw [ev x h,linear_of_add lin _ h.res]
  simp [g,P.s_one,t]

theorem all_units (ram : P.π^(p-1)= -(p:K)) (hn : 0<n) (np : n≤p) :
    ∃ L : K → ZMod p, Character L ∧
      (∀ {x}, Near P (1-x) (n+1) → L x=0) ∧
      ∀ {u}, UnitAt P u → L (1-P.π^n*u)=P.r u := by
  obtain ⟨L,l,z,t⟩ := raw ram hn np
  exact ⟨L,l,z,fun hu => graded l hn z t hu⟩

#print axioms all_units
end
end Proofs.Beal.VariableSplitFiltrationDual
