module

public import Proofs.Beal.VariableR301UnitAction
public import Proofs.Beal.VariableSplitSymbolComparison
import Mathlib.Tactic

/-! # Local character data indexed by the exceptional weight at conductor 301 -/

@[expose] public section
namespace Proofs.Beal.VariableR301LocalData
open VariableOrbitUnits (E)
open VariableR301Admissible (ξ)
open VariableR301UnitAction
open VariableSplitSymbolBoundaryZero VariableSplitSymbolCorrected
open VariableSplitSymbolCorrectedFive VariableSplitSymbolTorsionLift
open VariableSplitFiltrationTop VariableSplitFiltrationResidue VariableSplitFiltrationStep
open scoped VariableR301GlobalField
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {ι : E 301 →+* K}

structure Base (m : ℕ) (ι : E 301 →+* K) where
  P : Place K 43
  w : Action P
  tame : Tame w
  weight : w.z = 3^m
  ext : ∀ x, ι (b s x) = w.σ (ι x)
  R : K → ZMod 43
  add : Character R
  normal : R (ι ξ) = 1
  L : K → ZMod (43^2)
  linear : Character L
  D : K → ZMod (43^2)
  first : ∀ {x : K}, x ≠ 0 → 1-x ≠ 0 →
    red (D x) = red (L x) * R (1-x) - red (L (1-x)) * R x
  raw : Raw D

namespace Base
variable {m : ℕ} (h : Base m ι)

def digit (x : Kˣ) := red (h.L (x:K))

theorem additive (x y : Kˣ) : h.digit (x*y) = h.digit x + h.digit y := by
  rw [digit,digit,digit,Units.val_mul,h.linear x.ne_zero y.ne_zero,map_add]

def Acts (g : Gal(Ω/K)) : Prop := ∀ {x : K} {a : Ω}, x ≠ 0 → a^43 = algebraMap K Ω x →
  g a = (algebraMap K Ω (ι ξ))^(red (h.L x)).val * a

def inputs {r : Ω → ZMod (43^2)} (hr : Lift h.R r) {g : Gal(Ω/K)} (hg : h.Acts g) :
    Inputs 43 K Ω where
  ζ := ι ξ
  prim := VariableR301Admissible.hξ.map_of_injective ι.injective
  R := h.R
  add := h.add
  normal := h.normal
  r := r
  lift := hr
  L := h.L
  linear := h.linear
  D := h.D
  first := h.first
  g := g
  act := hg

def Small (Ω : Type*) [Field Ω] [Algebra K Ω] : Prop :=
  ∀ {r : Ω → ZMod (43^2)} (hr : Lift h.R r) {g : Gal(Ω/K)} (hg : h.Acts g),
    VariableSplitSymbolComparison.Deep (h.inputs hr hg) h.P

end Base

#print axioms Base.additive
#print axioms Base.inputs
end
end Proofs.Beal.VariableR301LocalData
