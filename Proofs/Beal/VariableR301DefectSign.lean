module

public import Proofs.Beal.VariableR301DefectNormalize
public import Proofs.Beal.VariableR301BranchTransfer
import Mathlib.Tactic

/-! # Elimination of the signed ambiguity at both defect weights

Averages kill the branch line and hence remove the ambiguity in the
sign, including at the three places indexed by 1, 2 and 4. Cubic
transfer then needs a single detection test on the common target.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301DefectSign
open Polynomial NumberField VariableCover VariableLocalization
open VariableExclusion (powerClass)
open VariableOrbitUnits (E)
open VariableCusp (Branch)
open VariableSplitSection (Extends)
open VariableSplitTameLine (OnLine)
open VariableOrbitCubicTransfer (Detects)
open VariableR301Admissible (β η)
open VariableR301UnitAction (Δ b s jIndex two b_s)
open VariableR301LiftAction (poly)
open VariableR301LiftWeights (weight)
open VariableR301Centered (Good)
open VariableR301BranchTransfer (cl)
open VariableR301BranchUnit (D)
open VariableR301DefectSupport (act Supported onto commute relative)
open scoped VariableR301GlobalField
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

local notation "Base" => E 301
variable {L : Type*} [Field L] [NumberField L]
    {K : Type*} [Field K] {u : Δ →* Gal(L/ℚ)} {R : Gal(L/ℚ)}
    {f : L →+* K} {σ : K ≃+* K}
local notation "αs" => AlgEquiv.toRingEquiv (u s)
local notation "S" => act (AlgEquiv.toRingEquiv (u s))
local notation "J" => act (AlgEquiv.toRingEquiv (u jIndex))
local notation "ρ" => R.toRingEquiv.toRingHom

theorem order (u : Δ →* Gal(L/ℚ)) (x : PowerClasses 43 L) :
    (act (u s).toRingEquiv)^[42] x=x := by
  have e (n : ℕ) : (act (u s).toRingEquiv)^[n] x=act ((u s)^n).toRingEquiv x := by
    induction n with
    | zero =>
      rw [Function.iterate_zero_apply,pow_zero]
      obtain ⟨y,rfl⟩ := onto x
      rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,pow_succ']
      obtain ⟨y,rfl⟩ := onto x
      rfl
  rw [e,←map_pow,show s^42=1 by decide,map_one]
  obtain ⟨y,rfl⟩ := onto x
  rfl

theorem abelian (u : Δ →* Gal(L/ℚ)) :
    Function.Commute (act (u jIndex).toRingEquiv) (act (u s).toRingEquiv) := by
  apply commute
  intro x
  exact congrArg (fun g : Gal(L/ℚ) => g x)
    (show u jIndex * u s=u s * u jIndex by rw [←map_mul,←map_mul,mul_comm])

omit [NumberField L] in
theorem compose (B : L ≃+* L) (x : PowerClasses 43 L) :
    powerMap 43 f (act B x)=powerMap 43 (f.comp B.toRingHom) x := by
  obtain ⟨y,rfl⟩ := onto x
  rfl

variable [Algebra Base L] {τ : Gal(L/Base)}
local notation "T" => act τ.toRingEquiv

theorem eta_s (ext : Extends (b s) (u s)) (br : Branch) : S (cl L (η br))=cl L (η br) := by
  rw [b_s] at ext
  have tame : VariableR301GlobalField.tameGal (β br)=β br :=
    VariableR301Admissible.tame_fixed (σ:=VariableR301GlobalField.σ.toRingHom)
      VariableR301GlobalField.hs br
  apply congrArg (powerClass 43)
  apply Units.ext
  exact (ext (η br:Base)).trans (congrArg (algebraMap Base L)
    (show VariableR301GlobalField.tameGal (((2*β br)⁻¹)^2)=_ by
      rw [map_pow,map_inv₀,map_mul,map_ofNat,tame]; rfl))

variable {m : ℕ} [IsSplittingField Base L (poly m)]

theorem class_excluded (hm : Good m) (ext : ∀ d, Extends (b d) (u d))
    (hR : Extends two R)
    (comm : ∀ d, Function.Commute (u d).toRingEquiv R.toRingEquiv)
    (compat : ∀ y, f (u s y) = σ (f y))
    (det : Detects (G:=PowerClasses 43 L) (F:=PowerClasses 43 K)
      T J S (powerMap 43 f) Supported (weight m) (cl L D))
    (br : Branch) (x : PowerClasses 43 L)
    (away : Supported x) (sign : ∃ p : ℤ, x*J x=(cl L (η br))^p)
    {n : ℤ} (hn : ¬(43:ℤ) ∣ n) (rel : T x/x=(cl L (η br))^n)
    (one : OnLine 43 f x (cl L (η br)))
    (second : OnLine 43 (f.comp ρ) x (cl L (η br)))
    (four : OnLine 43 ((f.comp ρ).comp ρ) x (cl L (η br))) : False := by
  have fixed : T (cl L (η br))=cl L (η br) :=
    congrArg (powerClass 43) (Units.ext (τ.commutes (η br:Base)))
  have hS := ext s
  rw [b_s] at hS
  have hτ := relative (τ:=τ.toRingEquiv) (A:=αs)
    (VariableR301LiftWeights.tame hm L hS τ)
  obtain ⟨y,supp,neg,wt,diff,van⟩ := VariableR301DefectNormalize.normalize
    αs (u jIndex).toRingEquiv τ.toRingEquiv m σ (order u) hτ (abelian u)
    fixed (eta_s (u:=u) (ext s) br) away sign hn rel
  refine VariableR301BranchTransfer.transfer (F:=PowerClasses 43 K) (x:=y) hR T J S (powerMap 43 f) Supported br
    (relative (τ:=τ.toRingEquiv) (A:=R.toRingEquiv)
      (VariableR301LiftWeights.cubic hm L hR τ))
    (commute (comm jIndex)) (commute (comm s))
    VariableR301DefectSupport.mul VariableR301DefectSupport.power
    (VariableR301DefectSupport.rotate R.toRingEquiv)
    det supp neg wt fixed diff (van f compat one) ?_ ?_
  · rw [compose]
    apply van _ _ second
    intro z
    change f (R.toRingEquiv (αs z))=σ (f (R z))
    rw [←comm s z]
    exact compat _
  · rw [compose,compose]
    apply van _ _ four
    intro z
    change f (R.toRingEquiv (R.toRingEquiv (αs z)))=σ (f (R (R z)))
    rw [←comm s z,←comm s (R.toRingEquiv z)]
    exact compat _

#print axioms order
#print axioms abelian
#print axioms eta_s
#print axioms class_excluded

end
end Proofs.Beal.VariableR301DefectSign
