module

public import Proofs.Beal.VariableOrbitCubicTrace
import Mathlib.Tactic

/-! # A three-place obstruction to a Kummer difference -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCubicTransfer
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitCubicTrace
variable {G F : Type*} [CommGroup G] [CommGroup F]
  (R τ J S : G →* G) (f : G →* F) (P : G → Prop)

def Detects (e : ℕ) (d : G) : Prop :=
  ∀ w, P w → J w=w⁻¹ → S w=w^e → τ w/w=d → f w≠1

theorem transfer {e k r : ℕ} {x y d : G}
    (conj : ∀ w, τ (R w)=R (τ^[r] w))
    (jr : Function.Commute J R) (sr : Function.Commute S R)
    (mul : ∀ a b, P a → P b → P (a*b)) (pow : ∀ a (n : ℕ), P a → P (a^n))
    (rot : ∀ a, P a → P (R a))
    (det : Detects τ J S f P e d)
    (normalize : ∃ n : ℕ, mix R (r*k) y ^ n=d)
    (hx : P x) (neg : J x=x⁻¹) (wt : S x=x^e) (fixed : τ y=y) (eq : τ x/x=y)
    (h : f x=1) (l : f (R x)=1) (u : f (R (R x))=1) : False := by
  obtain ⟨n,hn⟩ := normalize
  apply det ((mix R k x)^n) (pow _ n (stable R P mul pow hx (rot _ hx) (rot _ (rot _ hx)) k))
  · rw [map_pow,commute R J jr,neg,map_inv,inv_pow]
  · rw [map_pow,commute R S sr,wt,map_pow,pow_right_comm]
  · rw [map_pow,←div_pow,difference R τ conj fixed eq,hn]
  · rw [map_pow,vanishes R f h l u,one_pow]

#print axioms transfer

end
end Proofs.Beal.VariableOrbitCubicTransfer
