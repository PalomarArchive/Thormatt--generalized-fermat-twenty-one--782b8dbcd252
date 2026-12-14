module

public import Proofs.Beal.VariableMoving
public import Proofs.Beal.VariableLinear
import Mathlib.Tactic

/-! # Simultaneous lifting with g moving blocks

Write q = 2g+1. One digit of a centre first contributes m digits later
when the centre has multiplicity q^m. The missing coefficients can be
corrected together as long as the g squared residues are distinct.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp
open Polynomial
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

variable {R K : Type*} [CommRing R] [Field K] {π : R →+* K}
variable {q g n m r : ℕ} {G A D P Q V S : R[X]} {centers : Fin g → R}

theorem Root.improve (s : Root q G S r) (hr : 1 ≤ r) (hg : 2*g+1=q) :
    ∃ T, Root q G T (r+1) ∧ (q:R[X])^r ∣ T-S := by
  let c := (g:R[X])+1
  let T := S-c*(S^2-G)
  have d : (q:R[X]) ∣ S^2-G := (dvd_pow_self _ (by omega : r≠0)).trans s.square
  have h : 2*c = (q:R[X])+1 := by
    unfold c
    rw [←hg]
    push_cast
    ring
  have small : (q:R[X]) ∣ 1-2*c*S+c^2*(S^2-G) := by
    rw [show 1-2*c*S+c^2*(S^2-G) = -q-2*c*(S-1)+c^2*(S^2-G) by
      linear_combination -h]
    exact dvd_add (dvd_sub (dvd_neg.mpr dvd_rfl) (dvd_mul_of_dvd_right s.unit _))
      (dvd_mul_of_dvd_right d _)
  refine ⟨T,⟨?_,?_⟩,?_⟩
  · unfold T
    rw [sub_right_comm]
    exact dvd_sub s.unit (dvd_mul_of_dvd_right d _)
  · rw [pow_succ, show T^2-G=(S^2-G)*(1-2*c*S+c^2*(S^2-G)) by unfold T; ring]
    exact mul_dvd_mul s.square small
  · rw [show T-S = -(c*(S^2-G)) by unfold T; ring]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right s.square _)

theorem exists_root (hg : 2*g+1=q) (hG : (q:R[X]) ∣ G-1) (m : ℕ) :
    ∃ S, Root q G S (m+1) := by
  induction m with
  | zero =>
    refine ⟨1,⟨by simp,?_⟩⟩
    rw [pow_one,one_pow,← neg_sub]
    exact dvd_neg.mpr hG
  | succ m ih =>
    obtain ⟨S,hS⟩ := ih
    obtain ⟨T,hT,_⟩ := hS.improve (by omega) hg
    exact ⟨T,hT⟩

theorem Fits.plus {a : ℕ} (hp : Fits n a P) (hf : Fits n a Q) (q r : ℕ) :
    Fits n a (P+(q:R[X])^r*Q) := by
  apply hp.add
  simpa only [map_pow,map_natCast] using hf.scale ((q:R)^r)

theorem Marked.unmark (ker : ∀ x, π x = 0 ↔ (q:R) ∣ x)
    (p : Marked π q G D n m 0) (s : Root q G S (m+1)) :
    ∃ P Q V : R[X], Shape q n P Q ∧ (q:R[X]) ∣ V-1 ∧
      (q:R[X])^(m+1) ∣ D*V - (P+S*Q) := by
  obtain ⟨P,Q,V,E,h,hv,eq,mark⟩ := p S s
  have zero : red π E = 0 := by
    rw [mul_zero] at mark
    exact (mul_eq_zero.mp mark).resolve_left (pow_ne_zero _ X_ne_zero)
  refine ⟨P,Q,V,h,hv,?_⟩
  rw [eq,add_sub_cancel_left,pow_succ]
  exact mul_dvd_mul dvd_rfl ((poly_dvd_iff ker E).mpr zero)

private theorem next_error {U Z E B C' : R[X]}
    (ker : ∀ x, π x = 0 ↔ (q:R) ∣ x) (hπ : (q:K)=0)
    (hr : 1 ≤ r) (unit : (q:R[X]) ∣ V-1) (s : (q:R[X]) ∣ S-1)
    (h : D*V = P+S*Q+(q:R[X])^r*E)
    (cancel : red π E = red π (D*U+Z+B+C')) :
    (q:R[X])^(r+1) ∣ (D-q^r*Z)*(V-q^r*U)-((P+q^r*B)+S*(Q+q^r*C')) := by
  let t := E-(D*U+Z*V+B+S*C')+(q:R[X])^r*Z*U
  have zero : red π t=0 := by
    simp only [t,map_add,map_sub,map_mul,map_pow,red_q hπ,zero_pow (show r≠0 by omega),
      zero_mul,add_zero,unit_reduction hπ unit,unit_reduction hπ s,one_mul,mul_one]
    simpa only [map_add,map_mul,sub_eq_zero] using cancel
  have dv : (q:R[X]) ∣ t := (poly_dvd_iff ker _).mpr zero
  rw [pow_succ,show (D-q^r*Z)*(V-q^r*U)-((P+q^r*B)+S*(Q+q^r*C')) = q^r*t by
    dsimp only [t]; linear_combination h]
  exact mul_dvd_mul dvd_rfl dv

structure Stage (π : R →+* K) (q : ℕ) (G A : R[X]) (centers : Fin g → R) (n m r : ℕ) where
  a : Fin g → R
  ra : ∀ i, π (a i) = π (centers i)
  P : R[X]
  Q : R[X]
  V : R[X]
  S : R[X]
  shape : Shape q n P Q
  unit : (q:R[X]) ∣ V-1
  root : Root q G S (r+m)
  congr : (q:R[X])^(r+m) ∣ motion q m A a*V - (P+S*Q)

def Near (p : Stage π q G A centers n m r) (y : Stage π q G A centers n m (r+1)) : Prop :=
  (∀ i, (q:R)^r ∣ y.a i-p.a i) ∧
  (q:R[X])^(r+m) ∣ y.P-p.P ∧ (q:R[X])^(r+m) ∣ y.Q-p.Q

theorem Stage.start (hg : 2*g+1=q) (ker : ∀ x, π x = 0 ↔ (q:R) ∣ x)
    (hG : (q:R[X]) ∣ G-1) (p : Marked π q G (motion q m A centers) n m 0) :
    Nonempty (Stage π q G A centers n m 1) := by
  obtain ⟨S,hs⟩ := exists_root hg hG m
  obtain ⟨P,Q,V,shape,unit,dv⟩ := p.unmark ker hs
  refine ⟨⟨centers,fun _ => rfl,P,Q,V,S,shape,unit,?_,?_⟩⟩
  · rw [Nat.add_comm]; exact hs
  · rw [Nat.add_comm]; exact dv

theorem Stage.red_motion (p : Stage π q G A centers n m r) :
    red π (motion q m A p.a) = red π (motion q m A centers) := by
  simp only [motion,block,map_mul,map_prod,map_pow,red_X_sub,p.ra]

variable (hg : 2*g+1=q) (hgpos : 0<g) (surj : Function.Surjective π)
  (ker : ∀ x, π x = 0 ↔ (q:R) ∣ x) (hπ : (q:K)=0)
  (ha : Function.Injective (fun i => π (centers i)^2))
  (hn : 2*g ≤ n) (mon : (red π (motion q m A centers)).Monic)
  (deg : (red π (motion q m A centers)).natDegree=n)
include hg hgpos surj ker hπ ha hn mon deg

theorem Stage.next (hr : 1 ≤ r) (p : Stage π q G A centers n m r) :
    ∃ y : Stage π q G A centers n m (r+1), Near p y := by
  have hpos : 1 ≤ r+m := by omega
  have odd : Odd q := ⟨g,hg.symm⟩
  let D := motion q m A p.a
  obtain ⟨S,hs,sd⟩ := p.root.improve hpos hg
  have div : (q:R[X])^(r+m) ∣ D*p.V-(p.P+S*p.Q) := by
    rw [show D*p.V-(p.P+S*p.Q) = (D*p.V-(p.P+p.S*p.Q))-(S-p.S)*p.Q by ring]
    exact dvd_sub p.congr (dvd_mul_of_dvd_left sd _)
  obtain ⟨E,he⟩ := div
  have eq : D*p.V=p.P+S*p.Q+(q:R[X])^(r+m)*E := by linear_combination he
  have gaps := gaps_of_error (π:=π) hg hπ hn hpos eq p.shape p.unit hs.unit
  have parts (i : Fin g) : red π D = (X-C (π (centers i)))*red π (piece q m A p.a i) := by
    have e := congrArg (red π) (pieces odd.pos m A p.a i)
    rw [map_mul,red_X_sub,p.ra] at e
    exact e
  rw [← p.red_motion] at mon deg
  obtain ⟨x,U,B,C',sh,hcancel⟩ :=
    linear_lift hg hgpos surj hn mon deg gaps (fun i => π (centers i))
      (piece q m A p.a) ha parts E
  obtain ⟨Z,hm,hZ⟩ := move_all (π:=π) hπ odd m r hr A p.a x
  have cancel : red π E = red π (D*U+Z+B+C') := by
    rw [hcancel]
    simp only [map_add,hZ,D]
  have vu : (q:R[X]) ∣ p.V-q^(r+m)*U-1 := by
    rw [sub_right_comm]
    exact dvd_sub p.unit (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : r+m≠0)) _)
  refine ⟨⟨fun i => p.a i+q^r*x i,?_,p.P+q^(r+m)*B,p.Q+q^(r+m)*C',
    p.V-q^(r+m)*U,S,⟨p.shape.1.plus sh.1 _ _,p.shape.2.plus sh.2 _ _⟩,vu,?_,?_⟩,?_⟩
  · intro i
    simp only [map_add,map_mul,map_pow,map_natCast,hπ,zero_pow (show r≠0 by omega),
      zero_mul,add_zero,p.ra]
  · rw [Nat.succ_add]; exact hs
  · rw [Nat.succ_add,hm]
    exact next_error ker hπ hpos p.unit hs.unit eq cancel
  · simp only [Near,add_sub_cancel_left]
    exact ⟨fun _ => dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩

theorem stages (hG : (q:R[X]) ∣ G-1) (p : Marked π q G (motion q m A centers) n m 0) :
    ∃ f : (i : ℕ) → Stage π q G A centers n m (i+1), ∀ i, Near (f i) (f (i+1)) := by
  let advance (i : ℕ) (s : Stage π q G A centers n m (i+1)) :=
    Stage.next hg hgpos surj ker hπ ha hn mon deg (by omega : 1 ≤ i+1) s
  let f : (i : ℕ) → Stage π q G A centers n m (i+1) := fun i =>
    Nat.rec (motive := fun j => Stage π q G A centers n m (j+1))
      (Classical.choice (Stage.start hg ker hG p)) (fun j s => (advance j s).choose) i
  exact ⟨f,fun i => (advance i (f i)).choose_spec⟩

#print axioms Root.improve
#print axioms Marked.unmark
#print axioms Stage.next
#print axioms stages
end
end Proofs.Beal.VariableCusp
