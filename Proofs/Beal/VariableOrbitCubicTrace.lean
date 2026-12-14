module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-! # Transport of a cyclic difference through a three-term projection -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCubicTrace
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {G : Type*} [CommGroup G] (R τ : G →* G)

/-- R is the lift of a three-cycle, acting on the Kummer generator
by conjugation. The formula itself needs no finite-order assumption. -/
def mix (k : ℕ) : G →* G :=
  (MonoidHom.id G) * ((powMonoidHom k).comp
    (R * ((powMonoidHom k).comp (R.comp R))))

theorem apply_mix (k : ℕ) (x : G) : mix R k x=x*(R x*R (R x)^k)^k := rfl

theorem relative {x d : G} (fixed : τ d=d) (eq : τ x / x=d) (n : ℕ) :
    τ^[n] x=d^n*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,map_mul,map_pow,fixed,div_eq_iff_eq_mul.mp eq,
      ←mul_assoc,←pow_succ]

theorem rotated {r : ℕ} (conj : ∀ x, τ (R x) = R (τ^[r] x))
    {x d : G} (fixed : τ d=d) (eq : τ x / x=d) :
    τ (R x) / R x = R d ^ r := by
  rw [conj,relative τ fixed eq,map_mul,mul_div_cancel_right,map_pow]

theorem difference {r : ℕ} (conj : ∀ x, τ (R x) = R (τ^[r] x))
    {x d : G} (fixed : τ d=d) (eq : τ x / x=d) (k : ℕ) :
    τ (mix R k x) / mix R k x = mix R (r*k) d := by
  have e := rotated R τ conj fixed eq
  have f : τ (R d ^ r) = R d ^ r := by
    rw [map_pow,conj,Function.iterate_fixed fixed]
  have u := rotated R τ conj f e
  rw [apply_mix,apply_mix,map_mul,map_pow,mul_div_mul_comm,eq,←div_pow,
    map_mul,map_pow,mul_div_mul_comm,e,←div_pow,u,map_pow]
  simp only [mul_pow,←pow_mul]
  rw [show r*r*k*k=r*k*(r*k) by ring]

theorem stable (P : G → Prop) (mul : ∀ a b, P a → P b → P (a*b))
    (power : ∀ a (n : ℕ), P a → P (a^n)) {x : G}
    (h : P x) (l : P (R x)) (u : P (R (R x))) (k : ℕ) :
    P (mix R k x) := mul _ _ h (power _ k (mul _ _ l (power _ k u)))

theorem commute (S : G →* G) (c : Function.Commute S R) (k : ℕ) (x : G) :
    S (mix R k x)=mix R k (S x) := by
  rw [apply_mix,apply_mix,map_mul,map_pow,map_mul,map_pow,c (R x),c x]

theorem vanishes {F : Type*} [CommGroup F] (f : G →* F) {x : G}
    (h : f x=1) (l : f (R x)=1) (u : f (R (R x))=1) (k : ℕ) :
    f (mix R k x) = 1 := by
  rw [apply_mix,map_mul,map_pow,map_mul,map_pow,h,l,u,one_pow,one_mul,one_mul,one_pow]

#print axioms difference
#print axioms stable
#print axioms vanishes

end
end Proofs.Beal.VariableOrbitCubicTrace
