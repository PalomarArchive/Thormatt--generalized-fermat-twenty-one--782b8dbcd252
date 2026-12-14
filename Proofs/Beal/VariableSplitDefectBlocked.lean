module

public import Proofs.Beal.VariableSplitDefectSupport
public import Proofs.Beal.VariableSplitUnitFinal
import Mathlib.Tactic

/-! # From a genuine division class to the forbidden second obstruction

The two local hypotheses only ask for membership in the branch line.
Averaging the signed class makes both restrictions vanish and supplies
the exact global eigencharacters. No transformation law on the original
point under the order-28 action is needed.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitDefectBlocked
open Polynomial NumberField VariableCover VariableLocalization VariableSplitInflation
  VariableSplitUnitAction VariableSplitSection VariableSplitDefectSupport
  VariableSplitGoodAway VariableSplitVirtualBase VariableSplitUnitBranches
  VariableR203OrbitUnits VariableR203Kernel VariableSplitKummer VariableSplitCentered
  VariableCusp VariableSplitUnitFinal
open VariableSplitDefectAverage (trace eigen normalize)
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 370000
set_option maxRecDepth 9000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Odd 29) := ⟨by decide⟩

private theorem mixed {C : Type*} [CommGroup C] (A : C →* C) (y : C) (m : ℤ)
    (h : A y=y^13) : A (y^m)=(y^m)^13 := by
  rw [map_zpow,h]
  exact (map_zpow (powMonoidHom 13) y m).symm

def OnLine {L K : Type*} [Field L] [Field K] (f : L →+* K) (x e : PowerClasses 29 L) : Prop :=
  ∃ m : ℤ, powerMap 29 f x=powerMap 29 f e ^ m

variable {L : Type} [Field L] [NumberField L] [Algebra E L]
    [IsSplittingField E L (radical 29 (centered hz hξ : O))]
    {K : Type*} [Field K] {u : Δ →* Gal(L/ℚ)} {R : Gal(L/ℚ)} {τ : Gal(L/E)}
    {f : L →+* K} {σ : K ≃+* K}
    (ext : ∀ d, Extends (b d) (u d))
    (comm : Function.Commute (u s).toRingEquiv R.toRingEquiv)
    (compat : ∀ y, f (u s y) = σ (f y))
    (blocked : Blocked u R τ f)
    (br : Branch)

local notation "S" => act (AlgEquiv.toRingEquiv (u s))
local notation "J" => act (AlgEquiv.toRingEquiv (u jIndex))
local notation "T" => act τ.toRingEquiv
local notation "Z" => cl L (η br)
local notation "i" => algebraMap E L
local notation "g" => f.comp R.toRingEquiv.toRingHom

omit [Algebra E L] [IsSplittingField E L (radical 29 (centered hz hξ : O))] in
theorem compose (x : PowerClasses 29 L) : powerMap 29 f (act R.toRingEquiv x) =
    powerMap 29 g x := by
  obtain ⟨x,rfl⟩ := onto x
  rfl

omit [Algebra E L] [IsSplittingField E L (radical 29 (centered hz hξ : O))] in
theorem commute (u : Δ →* Gal(L/ℚ)) : Function.Commute
    (act (u jIndex).toRingEquiv) (act (u s).toRingEquiv) := by
  apply VariableSplitInflation.commute
  intro x
  exact congrArg (fun a : Gal(L/ℚ) => a x) (show u jIndex * u s=u s * u jIndex by
    rw [←map_mul,←map_mul,mul_comm])

include ext comm compat blocked in
theorem class_excluded (x : PowerClasses 29 L)
    (away : ∀ (m : ℤ) (w : Lˣ), powerClass 29 w=(trace S 28 x)^m → Away w)
    (sign : ∃ p : ℤ, x * J x = Z^p)
    {n : ℤ} (hn : ¬ (29:ℤ) ∣ n) (rel : T x/x=Z^n)
    (one : OnLine f x Z) (fourth : OnLine g x Z) : False := by
  have tors : ∀ y : PowerClasses 29 L, y^29 = 1 := fun y => VariableKernel.classes_exponent y
  have Te : T Z=Z := congrArg (powerClass 29) (Units.ext (τ.commutes (η br:E)))
  have Se : S Z=Z := VariableSplitDefectSign.eta_s (ext s) br
  have fact := VariableSplitDefectAverage.defect (C:=PowerClasses 29 L) (x:=x) (e:=Z^n) S tors T (conjugation (ext s) τ)
    (show T (Z^n)=Z^n by rw [map_zpow,Te]) (show S (Z^n)=Z^n by rw [map_zpow,Se]) rel 28
  obtain ⟨m,hm⟩ := normalize (C:=PowerClasses 29 L) (x:=trace S 28 x) (e:=Z) T hn (tors Z) fact
  obtain ⟨w,hw⟩ := onto ((trace S 28 x)^m)
  refine blocked br w (away m w hw) ?_ ?_ (by rw [hw,hm]) ?_ ?_
  · obtain ⟨p,hp⟩ := sign
    have hj := VariableSplitDefectAverage.negative (C:=PowerClasses 29 L) (x:=x) S tors (orbit (ext s)) J (commute u)
      (show S (x*J x)=x*J x by rw [hp,map_zpow,Se])
    rw [hw,map_zpow,hj,inv_zpow]
  · rw [hw]
    exact mixed (C:=PowerClasses 29 L) S (trace S 28 x) m
      (eigen (C:=PowerClasses 29 L) S tors (orbit (ext s)) x)
  · rw [hw,map_zpow,local_trivial (σ:=σ) (e:=Z) (x:=x) (u s).toRingEquiv (orbit (ext s)) compat Se one,one_zpow]
  · have c : ∀ y, g (u s y) = σ (g y) := by
      intro y
      change f (R.toRingEquiv ((u s).toRingEquiv y))=σ (f (R y))
      rw [←comm y]
      exact compat _
    rw [compose,hw,map_zpow,local_trivial (σ:=σ) (e:=Z) (x:=x) (u s).toRingEquiv (orbit (ext s)) c Se fourth,one_zpow]

variable {d : L} [IsDedekindDomain (Cover 29 d)]
    (ha : (algebraMap E L (β br))^2=d) (na : algebraMap E L (β br) ≠ 0)

local notation "χ" => VariableSplitSigned.signedCharacter 29 ha na

include ext comm compat blocked in
theorem excluded (hr : IsPrimitiveRoot (i ξ) 29) (Q : ClassGroup (Cover 29 d))
    (jd : (u jIndex).toRingEquiv.toRingHom d=d)
    (fixed : classMap 29 (u jIndex).toRingEquiv.toRingHom jd (Q/rotateClass (i ξ) hr.pow_eq_one Q) =
      Q/rotateClass (i ξ) hr.pow_eq_one Q)
    {n : ℤ} (hn : ¬ (29:ℤ) ∣ n) (rel : T (χ Q) / χ Q=Z^n)
    (one : OnLine f (χ Q) Z) (fourth : OnLine g (χ Q) Z) : False := by
  refine class_excluded ext comm compat blocked br (χ Q) ?_ ?_ hn rel one fourth
  · have sa : (u s).toRingEquiv (i (β br))=i (β br) := by
      change u s (i (β br))=_
      rw [ext s _,VariableSplitDefectSign.beta_s]
    intro m w hw
    exact supported (u s).toRingEquiv ha na sa (good L br) Q m hw
  · have ja : (u jIndex).toRingEquiv.toRingHom (i (β br))= -(i (β br)) := by
      change u jIndex (i (β br))=_
      rw [ext jIndex _,VariableSplitDefectSign.beta_j,map_neg]
    have jr : (u jIndex).toRingEquiv.toRingHom (i ξ)=i ξ := by
      change u jIndex (i ξ)=_
      rw [ext jIndex _,VariableSplitDefectSign.xi_j]
    have he : (extUnit E L (η br):L)=((2*i (β br))⁻¹)^2 := by
      change i (((2*β br)⁻¹)^2)=_
      rw [map_pow,map_inv₀,map_mul,map_ofNat]
    exact VariableSplitDefectSign.negative ha na (i ξ) hr _ jd jr ja (extUnit E L (η br)) he Q fixed

#print axioms excluded
#print axioms class_excluded
end
end Proofs.Beal.VariableSplitDefectBlocked
