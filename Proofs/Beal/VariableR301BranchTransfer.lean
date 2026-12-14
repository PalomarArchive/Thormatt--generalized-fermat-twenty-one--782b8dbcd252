module

public import Proofs.Beal.VariableR301BranchUnit
public import Proofs.Beal.VariableSplitSection
import Mathlib.Tactic

/-! # A single obstruction suffices on every branch -/

@[expose] public section
namespace Proofs.Beal.VariableR301BranchTransfer
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitUnits VariableCusp VariableR301Admissible
open VariableR301UnitAction (two)
open VariableR301BranchUnit
open VariableCover VariableLocalization
open VariableExclusion (powerClass)
open VariableR301CubicBranch (target)
open VariableOrbitCubicTransfer (Detects)
open VariableSplitSection (Extends)
open scoped VariableR301GlobalField
local notation "K" => E 301

abbrev cl (L : Type*) [Field L] [Algebra K L] : Kˣ →* PowerClasses 43 L :=
  (powerMap 43 (algebraMap K L)).comp (powerClass 43)

variable {L : Type*} [Field L] [NumberField L] [Algebra K L] {U : Gal(L/ℚ)}
  (hU : Extends two U)
local notation "R" => powerMap 43 U.toRingEquiv.toRingHom

include hU

theorem rotate {a b : Kˣ} (h : two (a:K)=(b:K)) : R (cl L a)=cl L b :=
  congrArg (powerClass 43) (Units.ext ((hU (a:K)).trans (congrArg (algebraMap K L) h)))

theorem orbit : R (R (R (cl L h1))) = cl L h1 := by
  rw [rotate hU cycle.1,rotate hU cycle.2.1,rotate hU cycle.2.2]

theorem value : target R (cl L h1)=cl L D := by
  rw [target,rotate hU cycle.1,rotate hU cycle.2.1,D,map_mul,map_mul,map_pow,map_pow]

theorem branch (br : Branch) :
    cl L (η br)=(cl L h1 / R (cl L h1))^2 ∨
    ∃ c, R c=c ∧ cl L (η br)=((cl L h1)^2/R (cl L h1))^2*c := by
  rw [rotate hU cycle.1]
  by_cases h : br = .axis
  · subst br
    left
    rw [←_root_.map_div (cl L),←map_pow]
    exact congrArg (powerMap 43 (algebraMap K L)) axis_class
  · right
    refine ⟨cl L (constant br),rotate hU (constant_fixed h),?_⟩
    rw [infinity_class br,map_mul,map_pow,map_div,map_pow]

local notation "G" => PowerClasses 43 L

theorem transfer {F : Type*} [CommGroup F]
    (τ J S : G →* G) (f : G →* F) (P : G → Prop)
    {e : ℕ} {x : G} (br : Branch)
    (conj : ∀ w, τ (R w) = R (τ^[6] w))
    (jr : Function.Commute J R) (sr : Function.Commute S R)
    (mul : ∀ a b, P a → P b → P (a*b)) (pow : ∀ a (n : ℕ), P a → P (a^n))
    (rot : ∀ a, P a → P (R a))
    (det : Detects τ J S f P e (cl L D))
    (hx : P x) (neg : J x=x⁻¹) (wt : S x=x^e)
    (fixed : τ (cl L (η br))=cl L (η br)) (eq : τ x/x=cl L (η br))
    (one : f x=1) (second : f (R x)=1) (four : f (R (R x))=1) : False :=
  VariableR301CubicTransfer.transfer R τ J S f P (fun w => VariableKernel.classes_exponent w)
    conj jr sr mul pow rot (by rw [value hU];exact det) (orbit hU) (branch hU br)
    hx neg wt fixed eq one second four

#print axioms orbit
#print axioms value
#print axioms branch
#print axioms transfer

end
end Proofs.Beal.VariableR301BranchTransfer
