module

public import Proofs.Beal.VariableSplitUnitClosed
public import Proofs.Beal.VariableSplitSymbolComparison
public import Proofs.Beal.VariableSplitUnitTorsion
import Mathlib.Tactic

/-! # Local inputs for the conductor 203 unit orbit

The base data are independent of the auxiliary number field and of
all radical choices. For the doubled-precision sum, retain only the
action of simultaneous inversion on the first radicals. No condition
on third radicals or the action of any other group element is used
in that arithmetic test.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitLocalData
open VariableR203OrbitUnits VariableSplitUnitAction VariableSplitUnitObstruction
open VariableSplitUnitClosed VariableSplitSymbolBoundaryZero VariableSplitSymbolCorrected
open VariableSplitSymbolCorrectedFive VariableSplitSymbolTorsionLift
open VariableSplitFiltrationTop VariableSplitFiltrationResidue VariableSplitFiltrationStep
open VariableSplitUnitTorsion (bar)
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {ι : E →+* K}

structure Base (ι : E →+* K) where
  P : Place K 29
  w : Action P
  tame : Tame w
  weight : w.z = 2^19
  ext : ∀ x, ι (b s x) = w.σ (ι x)
  R : K → ZMod 29
  add : Character R
  normal : R (ι ξ) = 1
  L : K → ZMod (29^2)
  linear : Character L
  D : K → ZMod (29^2)
  first : ∀ {x : K}, x ≠ 0 → 1-x ≠ 0 →
    red (D x) = red (L x) * R (1-x) - red (L (1-x)) * R x
  raw : Raw D

def coeff (k : J) : ZMod (29^2) := (a k).val

theorem coeff_red (k : J) : red (coeff k) = a k := by
  rw [coeff,map_natCast,ZMod.natCast_zmod_val]

def flip (k : J) : J := (bar*k.1,k.2)

/-- Two equivariant first-root families evaluated at the chosen place. -/
def RealRoots (ι : E →+* K) (α β : J → Ω) : Prop :=
  ∃ (M : Type) (_ : Field M) (_ : Algebra E M) (σ : M ≃+* M) (e : M →+* Ω)
    (u v : J → M),
    (∀ x, e (algebraMap E M x) = algebraMap K Ω (ι x)) ∧
    (∀ x, σ (algebraMap E M x) = algebraMap E M (b bar x)) ∧
    (∀ k, u k ^ 29 = algebraMap E M (b k.1 (A k.2))) ∧
    (∀ k, v k ^ 29 = algebraMap E M (1-b k.1 (A k.2))) ∧
    (∀ k, σ (u k) = u (flip k)) ∧ (∀ k, σ (v k) = v (flip k)) ∧
    (∀ k, e (u k) = α k) ∧ ∀ k, e (v k) = β k

namespace Base
variable (h : Base ι)

def digit (x : Kˣ) := red (h.L (x:K))

theorem additive (x y : Kˣ) : h.digit (x*y) = h.digit x + h.digit y := by
  rw [digit,digit,digit,Units.val_mul,h.linear x.ne_zero y.ne_zero,map_add]

def Acts (g : Gal(Ω/K)) : Prop := ∀ {x : K} {a : Ω}, x ≠ 0 → a^29 = algebraMap K Ω x →
  g a = (algebraMap K Ω (ι ξ))^(red (h.L x)).val * a

def inputs {r : Ω → ZMod (29^2)} (hr : Lift h.R r) {g : Gal(Ω/K)} (hg : h.Acts g) :
    Inputs 29 K Ω where
  ζ := ι ξ
  prim := VariableR203Kernel.hξ.map_of_injective ι.injective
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

def residue (r : Ω → ZMod (29^2)) (α β : J → Ω) : ZMod (29^2) :=
  ∑ k, coeff k * (h.D (arg ι k) -
    (h.L (arg ι k) * r (β k) - h.L (1-arg ι k) * r (α k)))

def Small (Ω : Type*) [Field Ω] [Algebra K Ω] : Prop :=
  ∀ {r : Ω → ZMod (29^2)} (hr : Lift h.R r) {g : Gal(Ω/K)} (hg : h.Acts g),
    VariableSplitSymbolComparison.Deep (h.inputs hr hg) h.P

def Nonzero (Ω : Type*) [Field Ω] [Algebra K Ω] : Prop :=
  ∀ {r : Ω → ZMod (29^2)}, Lift h.R r → ∀ {α β : J → Ω},
    RealRoots ι α β → h.residue r α β ≠ 0

end Base

#print axioms coeff_red
#print axioms Base.additive
#print axioms Base.inputs
end
end Proofs.Beal.VariableSplitUnitLocalData
