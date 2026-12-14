module

public import Proofs.Beal.VariableSplitFiltrationDual
import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic

/-! # Tame digit characters by averaging

The order of the automorphism need only divide p−1. Averaging
the graded character with inverse weight gives the requested negative
residue on degree n since p−1 equals −1 in the residue field.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationDigits
open VariableSplitFiltrationTop VariableSplitFiltrationResidue
  VariableSplitFiltrationStep VariableSplitFiltration VariableSplitFiltrationDual
noncomputable section
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] {p n : ℕ} [Fact p.Prime]
variable {P : Place K p} {A : Action P} {x y u : K} {L : K → ZMod p}

def Period (A : Action P) : Prop := ∀ x : K, A.σ^[p-1] x=x

theorem preserve (A : Action P) (x : K) : P.v (A.σ x)=P.v x := by
  by_cases h : x=0
  · rw [h,map_zero]
  obtain ⟨k,u,hu,rfl⟩ := VariableSplitFiltrationStep.factor P h
  have eq : P.v (P.s A.b^k)=0 := by
    cases k with
    | ofNat m => simp [P.v.map_pow,P.sec A.bn]
    | negSucc m => simp [zpow_negSucc,P.v.map_inv,P.v.map_pow,P.sec A.bn]
  rw [map_mul,map_zpow₀,A.pi,mul_zpow,P.v.map_mul,P.v.map_mul,eq,
    show P.v (A.σ u)=0 from A.units hu,P.v.map_mul,show P.v u=0 from hu,add_zero]

theorem transported (A : Action P) (z : ∀ {x}, Near P (1-x) (n+1) → L x=0)
    (h : Near P (1-x) (n+1)) (i : ℕ) : L (A.σ^[i] x)=0 := by
  induction i generalizing x with
  | zero => exact z h
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    rwa [Near,show 1-A.σ x=A.σ (1-x) by rw [map_sub,map_one],preserve]

theorem top (A : Action P) (t : ∀ {u}, UnitAt P u → L (1-P.π^n*u)=P.r u)
    (h : UnitAt P u) (i : ℕ) :
    L (A.σ^[i] (1-P.π^n*u))=(A.b^n)^i * P.r u := by
  induction i generalizing u with
  | zero => simpa using t h
  | succ i ih =>
    have nb := pow_ne_zero n A.bn
    have a : UnitAt P (P.s (A.b^n)) := P.sec nb
    rw [Function.iterate_succ_apply,map_sub,map_one,map_mul,A.pi_pow,mul_assoc,
      ih (a.mul (A.units h)),P.mul a.int (A.units h).int,P.lift nb,A.res h,pow_succ,mul_assoc]

def average (A : Action P) (n : ℕ) (L : K → ZMod p) (x : K) :=
  ∑ i ∈ Finset.range (p-1), (A.b^n)⁻¹^i * L (A.σ^[i] x)

theorem average_char (A : Action P) (n : ℕ) (l : Character L) :
    Character (average A n L) := by
  intro x y hx hy
  unfold average
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  clear hi
  rw [←mul_add]
  apply congrArg (_ * ·)
  induction i generalizing x y with
  | zero => exact l hx hy
  | succ i ih =>
    rw [Function.iterate_succ_apply,map_mul,Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact ih ((map_ne_zero A.σ).mpr hx) ((map_ne_zero A.σ).mpr hy)

theorem average_eigen (per : Period A) (n : ℕ) (L : K → ZMod p) (x : K) :
    average A n L (A.σ x)=A.b^n * average A n L x := by
  let F := fun i : ℕ => (A.b^n)⁻¹^i * L (A.σ^[i] x)
  have nb := pow_ne_zero n A.bn
  have e : F (p-1)=F 0 := by
    simp [F,per x,ZMod.pow_card_sub_one_eq_one nb]
  have sum : ∑ i ∈ Finset.range (p-1), F (i+1) = ∑ i ∈ Finset.range (p-1), F i := by
    have h := (Finset.sum_range_succ' F (p-1)).symm.trans (Finset.sum_range_succ F (p-1))
    rw [e] at h
    exact add_right_cancel h
  change _ = A.b^n * ∑ i ∈ Finset.range (p-1), F i
  rw [←sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold F
  rw [Function.iterate_succ_apply,pow_succ',←mul_assoc,←mul_assoc,mul_inv_cancel₀ nb,one_mul]

theorem average_unit (A : Action P)
    (t : ∀ {u}, UnitAt P u → L (1-P.π^n*u)=P.r u) (h : UnitAt P u) :
    average A n L (1-P.π^n*u) = -P.r u := by
  unfold average
  have ev (i : ℕ) : (A.b^n)⁻¹^i * L (A.σ^[i] (1-P.π^n*u))=P.r u := by
    rw [top A t h,←mul_assoc,←mul_pow,inv_mul_cancel₀ (pow_ne_zero n A.bn),one_pow,one_mul]
  simp_rw [ev]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_sub (Fact.out : p.Prime).pos,
    ZMod.natCast_self,Nat.cast_one,zero_sub,neg_one_mul]

theorem digit (ram : P.π^(p-1)= -(p:K)) (per : Period A) (hn : 0<n) (np : n≤p) :
    ∃ d : K → ZMod p, Digit A n d := by
  obtain ⟨L,l,z,t⟩ := all_units ram hn np
  refine ⟨average A n L,average_char A n l,fun {_} _ => average_eigen per n L _,
    fun hu => average_unit A t hu,?_⟩
  intro x hx
  apply Finset.sum_eq_zero
  intro i _
  rw [transported A z (show Near P (1-(1-x)) (n+1) by simpa using hx),mul_zero]

theorem digits (ram : P.π^(p-1)= -(p:K)) (per : Period A) :
    ∃ d : ℕ → K → ZMod p, Digits A d := by
  classical
  refine ⟨fun n => if h : 0<n ∧ n≤p then (digit ram per h.1 h.2).choose
    else fun _ => 0,?_⟩
  intro n hn np
  dsimp only
  rw [dite_eq_left (show 0<n ∧ n≤p from ⟨hn,np⟩)]
  exact (digit ram per hn np).choose_spec

theorem exterior_of_cut {f : K → ZMod p}
    (ram : P.π^(p-1)= -(p:K)) (per : Period A) (nz : A.z ≠ A.b)
    (r : Relation f) (z : f 0=0) (o : f 1=0) (E : Eigen A f) (cut : Cut P f p) :
    ∃ d M : ℕ → K → ZMod p, Digits A d ∧ (∀ i, Character (M i)) ∧
      ∀ x : K, f x=∑ i ∈ Finset.range p, wedge (d (i+1)) (M i) x := by
  obtain ⟨d,hd⟩ := digits ram per
  obtain ⟨M,m,e⟩ := exterior (five r z o E) cut E nz hd le_rfl
  exact ⟨d,M,hd,m,e⟩

theorem boundary {f g : K → ZMod p}
    (ram : P.π^(p-1)= -(p:K)) (per : Period A) (nz : A.z ≠ A.b)
    (r : Relation f) (z : f 0=0) (o : f 1=0) (E : Eigen A f)
    (cut : Cut P f (2*p)) (bn : A.b ≠ 1) (h : UnitChar P g)
    (w : ∀ {x}, UnitAt P x → A.b*g (A.σ x)=A.z*g x)
    (ker : ∀ {x}, UnitAt P x → g x=0 → f (P.π^(2*p)*x)=0)
    (band : ∀ i : ℕ, p < i → i < 2*p → ∀ {u}, UnitAt P u → f (P.π^i*u)=0)
    {I : Type*} (s : Finset I) (x : I → K) (c : I → ZMod p)
    (zero : ∀ L M : K → ZMod p, Character L → Character M →
      ∑ i ∈ s, c i * wedge L M (x i)=0) :
    ∑ i ∈ s, c i * f (x i)=0 := by
  obtain ⟨d,D⟩ := digits ram per
  have F := five r z o E
  exact boundary_zero F (cutoff F cut E bn h w ker band) E nz D s x c zero

#print axioms digits
#print axioms exterior_of_cut
#print axioms boundary
end
end Proofs.Beal.VariableSplitFiltrationDigits
