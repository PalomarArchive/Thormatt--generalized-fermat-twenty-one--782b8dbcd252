module

public import Proofs.Beal.VariableR301CubicBranch
public import Proofs.Beal.VariableOrbitCubicTransfer
import Mathlib.Tactic

/-! # Three local images give the same signed target in both exceptional weights -/

@[expose] public section
namespace Proofs.Beal.VariableR301CubicTransfer
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitCubicTrace VariableOrbitCubicTransfer VariableR301CubicBranch

variable {G F : Type*} [CommGroup G] [CommGroup F]
    (R τ J S : G →* G) (f : G →* F) (P : G → Prop)

theorem transfer (tor : ∀ x : G, x^43=1) {e : ℕ} {x y h : G}
    (conj : ∀ w, τ (R w) = R (τ^[6] w))
    (jr : Function.Commute J R) (sr : Function.Commute S R)
    (mul : ∀ a b, P a → P b → P (a*b)) (pow : ∀ a (n : ℕ), P a → P (a^n))
    (rot : ∀ a, P a → P (R a))
    (det : Detects τ J S f P e (target R h))
    (cycle : R (R (R h))=h)
    (br : y=(h/R h)^2 ∨ ∃ c, R c=c ∧ y=(h^2/R h)^2*c)
    (hx : P x) (neg : J x=x⁻¹) (wt : S x=x^e) (fixed : τ y=y) (eq : τ x/x=y)
    (one : f x=1) (two : f (R x)=1) (four : f (R (R x))=1) : False :=
  VariableOrbitCubicTransfer.transfer R τ J S f P (r:=6) (k:=6) conj jr sr mul pow rot det
    (branch R tor cycle br) hx neg wt fixed eq one two four

#print axioms transfer

end
end Proofs.Beal.VariableR301CubicTransfer
