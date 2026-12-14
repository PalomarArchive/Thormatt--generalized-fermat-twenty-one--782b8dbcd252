module

public import Proofs.Beal.VariableR301UnitAtoms
public import Proofs.Beal.VariableR301UnitObstruction
import Mathlib.Tactic

/-! # Project the monomial corrections out of the exterior sum

The simultaneous inversion acts trivially on the summation weights
and on every real coordinate. It negates each monomial correction.
The corrections in a single row are proportional, so the pure
quadratic term vanishes before averaging.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitTorsion
open VariableR301UnitAction VariableR301UnitReal
open VariableR301UnitAnchor VariableSplitSymbolCoordinate VariableR301Boundary VariableR301CubicData
open VariableR301UnitAtoms VariableR301UnitObstruction
local notation "E" => VariableOrbitUnits.E 301
noncomputable section
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxHeartbeats 1400000

def bar : Δ := (Multiplicative.ofAdd 1,-1)

def rate (m : ℕ) (d : Δ) := sign d * (d.2:R)^(42-m)

theorem fixed {m : ℕ} (hm : VariableR301Centered.Good m) (d : Δ) : rate m (bar*d) = rate m d := by
  have e : sign bar = -1 := by decide
  rw [rate,rate,VariableR301UnitObstruction.sign_mul,e,Prod.snd_mul,Units.val_mul,show (bar.2:R) = -1 by rfl,mul_pow,
    show (-1:R)^(42-m) = -1 by rcases hm with rfl|rfl <;> decide]
  ring

variable {φ ψ : E → R} (h : Functional φ) (k : Functional ψ)

include h in
theorem stable (d : Δ) : pull (real φ) (bar*d) = pull (real φ) d := by
  funext x
  simp only [pull,Prod.fst_mul,Prod.snd_mul,VariableR301UnitAction.sign_mul,Units.val_mul,
    show sign7 bar.1 = -1 by decide,show (bar.2:R) = -1 by rfl,one_mul,neg_mul,
    symmetric h]

def det (r : Row) (f g : Atom → R) : R := U f r * V g r - V f r * U g r

def raw (φ ψ : E → R) (r : Row) (d : Δ) : R :=
  let x := b d (VariableR301UnitTarget.A r.1 r.2.1 r.2.2.1)
  φ x * ψ (1-x) - φ (1-x) * ψ x

def clean (F G : Plane) (r : Row) (d : Δ) := det r (pull F d) (pull G d)

include h k in
theorem twice (r : Row) (hr : good r) (d : Δ) :
    raw φ ψ r d + raw φ ψ r (bar*d) = 2 * clean (real φ) (real ψ) r d := by
  obtain ⟨i,j,m,c⟩ := r
  obtain ⟨hi,hj,hij,_⟩ := hr
  unfold raw clean det
  dsimp only
  have comp (s : Δ) : 1-b s (VariableR301UnitTarget.A i j m) =
      b s (1-VariableR301UnitTarget.A i j m) := by rw [map_sub,map_one]
  simp only [comp,first h _ i j m c hi hij,first k _ i j m c hi hij,
    second h _ i j m c hj hij,second k _ i j m c hj hij,stable h,stable k,
    Prod.snd_mul,Units.val_mul,show (bar.2:R) = -1 by rfl]
  ring

include h k in
theorem remove {m : ℕ} (hm : VariableR301Centered.Good m) (r : Row) (hr : good r) :
    ∑ d : Δ, rate m d * raw φ ψ r d =
    ∑ d : Δ, rate m d * clean (real φ) (real ψ) r d := by
  have e : ∑ d : Δ, rate m d * raw φ ψ r (bar*d) =
      ∑ d : Δ, rate m d * raw φ ψ r d := by
    simpa only [show ∀ d, Equiv.mulLeft bar d = bar*d from fun _ => rfl,fixed hm] using
      (Equiv.sum_comp (Equiv.mulLeft bar) (fun d : Δ => rate m d * raw φ ψ r d))
  apply mul_left_cancel₀ (by decide : (2:R) ≠ 0)
  rw [two_mul,←e]
  conv_lhs => lhs; rw [e]
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [←mul_add,twice h k r hr]
  ring

#print axioms stable
#print axioms twice
#print axioms remove
end
end Proofs.Beal.VariableR301UnitTorsion
