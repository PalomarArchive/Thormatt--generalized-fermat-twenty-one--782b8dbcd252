module

public import Proofs.Beal.VariableLift
public import Proofs.Beal.VariableLimits
import Mathlib.Tactic

/-! # A simultaneous factorization in every odd degree

The parameters converge in the coefficient ring. A uniform support bound
makes it possible to take limits of P and Q in that ring's polynomial
algebra. The auxiliary unit and square root can vary with the precision.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp
open Polynomial
noncomputable section
set_option maxHeartbeats 800000

variable {R K : Type*} [CommRing R] [Field K] {π : R →+* K}
variable {q g n m r : ℕ} {G A P Q : R[X]} {centers : Fin g → R}

private theorem use_limit (hπ : (q:K)=0) (odd : Odd q)
    (p : Stage π q G A centers n m r) (hr : 1 ≤ r) {a : Fin g → R}
    (ha : ∀ i, (q:R)^r ∣ a i-p.a i)
    (hp : (q:R[X])^r ∣ P-p.P) (hq : (q:R[X])^r ∣ Q-p.Q) :
    (q:R[X])^r ∣ motion q m A a*p.V-(P+p.S*Q) := by
  choose x hx using ha
  have e : a = fun i => p.a i+(q:R)^r*x i := by
    funext i
    linear_combination hx i
  obtain ⟨E,eq,_⟩ := move_all (π:=π) hπ odd m r hr A p.a x
  rw [e,eq]
  have h := dvd_sub (dvd_sub ((pow_dvd_pow _ (Nat.le_add_right r m)).trans p.congr)
    (dvd_mul_of_dvd_left ((pow_dvd_pow (q:R[X]) (Nat.le_add_right r m)).trans
      (dvd_mul_right _ E)) p.V)) (dvd_add hp (dvd_mul_of_dvd_right hq p.S))
  convert h using 1
  ring

variable [IsAdicComplete (Ideal.span {(q:R)}) R]

theorem motion_limit (hg : 2*g+1=q) (hgpos : 0<g) (surj : Function.Surjective π)
    (ker : ∀ x, π x = 0 ↔ (q:R) ∣ x) (hπ : (q:K)=0)
    (ha : Function.Injective (fun i => π (centers i)^2))
    (hn : 2*g ≤ n) (mon : (red π (motion q m A centers)).Monic)
    (deg : (red π (motion q m A centers)).natDegree=n)
    (hG : (q:R[X]) ∣ G-1) (p : Marked π q G (motion q m A centers) n m 0) :
    ∃ (a : Fin g → R) (P Q : R[X]), (∀ j, π (a j) = π (centers j)) ∧
      Shape q n P Q ∧ ∀ i : ℕ, ∃ S V : R[X], Root q G S (i+1) ∧ (q:R[X]) ∣ V-1 ∧
        (q:R[X])^(i+1) ∣ motion q m A a*V-(P+S*Q) := by
  obtain ⟨f,step⟩ := stages hg hgpos surj ker hπ ha hn mon deg hG p
  have lim (j : Fin g) : ∃ u, π u = π (centers j) ∧
      ∀ i, (q:R)^(i+1) ∣ u - (f i).a j :=
    point_limit (f:=fun i => (f i).a j) hπ (fun i => (f i).ra j) (fun i => (step i).1 j)
  choose a ra la using lim
  obtain ⟨P,sp,lp⟩ := fit_limit (q:=q) (f:=fun i => (f i).P)
    (fun i => (f i).shape.1) (fun i => (pow_dvd_pow _ (Nat.le_add_right _ m)).trans (step i).2.1)
  obtain ⟨Q,sq,lq⟩ := fit_limit (q:=q) (f:=fun i => (f i).Q)
    (fun i => (f i).shape.2) (fun i => (pow_dvd_pow _ (Nat.le_add_right _ m)).trans (step i).2.2)
  exact ⟨a,P,Q,ra,⟨sp,sq⟩,fun i =>
    ⟨(f i).S,(f i).V,(f i).root.reduce _ (by omega),(f i).unit,
      use_limit hπ ⟨g,hg.symm⟩ (f i) (by omega) (fun j => la j i) (lp i) (lq i)⟩⟩

#print axioms motion_limit
end
end Proofs.Beal.VariableCusp
