module

public import Proofs.Beal.VariableSplitUnitAtoms
import Mathlib.Tactic

/-! # Project the monomial corrections out of the exterior sum

The simultaneous inversion acts trivially on the summation weights
and on every real coordinate. It negates each monomial correction.
The corrections in a single row are proportional, so the pure
quadratic term vanishes before averaging.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitTorsion
open VariableR203OrbitUnits VariableSplitUnitAction VariableSplitUnitReal
open VariableSplitUnitAnchor VariableSplitSymbolCoordinate VariableSplitSingleBoundary
open VariableSplitUnitAtoms VariableSplitUnitObstruction
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxHeartbeats 1400000

def bar : Δ := (Multiplicative.ofAdd 1,-1)

def rate (d : Δ) := sign d * (d.2:R)^9

theorem fixed (d : Δ) : rate (bar*d) = rate d := by
  have e : sign bar = -1 := by decide
  rw [rate,rate,VariableSplitUnitObstruction.sign_mul,e,Prod.snd_mul,Units.val_mul,show (bar.2:R) = -1 by rfl,mul_pow,
    show (-1:R)^9 = -1 by decide]
  ring

variable {φ ψ : E → R} (h : Functional φ) (k : Functional ψ)

include h in
theorem stable (d : Δ) : pull (real φ) (bar*d) = pull (real φ) d := by
  funext x
  simp only [pull,Prod.fst_mul,Prod.snd_mul,VariableSplitUnitAction.sign_mul,Units.val_mul,
    show sign7 bar.1 = -1 by decide,show (bar.2:R) = -1 by rfl,one_mul,neg_mul,
    symmetric h]

def det (r : Row) (f g : Atom → R) : R := U f r * V g r - V f r * U g r

def raw (φ ψ : E → R) (r : Row) (d : Δ) : R :=
  let x := b d (VariableSplitUnitTarget.A r.1 r.2.1 r.2.2.1)
  φ x * ψ (1-x) - φ (1-x) * ψ x

def clean (F G : Plane) (r : Row) (d : Δ) := det r (pull F d) (pull G d)

include h k in
theorem twice (r : Row) (hr : good r) (d : Δ) :
    raw φ ψ r d + raw φ ψ r (bar*d) = 2 * clean (real φ) (real ψ) r d := by
  obtain ⟨i,j,m,c⟩ := r
  obtain ⟨hi,hj,hij,_⟩ := hr
  unfold raw clean det
  dsimp only
  have comp (s : Δ) : 1-b s (VariableSplitUnitTarget.A i j m) =
      b s (1-VariableSplitUnitTarget.A i j m) := by rw [map_sub,map_one]
  simp only [comp,first h _ i j m c hi hij,first k _ i j m c hi hij,
    second h _ i j m c hj hij,second k _ i j m c hj hij,stable h,stable k,
    Prod.snd_mul,Units.val_mul,show (bar.2:R) = -1 by rfl]
  ring

include h k in
theorem remove (r : Row) (hr : good r) :
    ∑ d : Δ, rate d * raw φ ψ r d =
    ∑ d : Δ, rate d * clean (real φ) (real ψ) r d := by
  have e : ∑ d : Δ, rate d * raw φ ψ r (bar*d) =
      ∑ d : Δ, rate d * raw φ ψ r d := by
    simpa only [show ∀ d, Equiv.mulLeft bar d = bar*d from fun _ => rfl,fixed] using
      (Equiv.sum_comp (Equiv.mulLeft bar) (fun d : Δ => rate d * raw φ ψ r d))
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
end Proofs.Beal.VariableSplitUnitTorsion
