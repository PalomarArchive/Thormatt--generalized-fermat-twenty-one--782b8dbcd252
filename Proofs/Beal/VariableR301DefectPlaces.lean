module

public import Proofs.Beal.VariableR301DefectAway
public import Proofs.Beal.VariableR301DefectRotations
import Mathlib.Tactic

/-! # Arithmetic data in either of the two radical fields -/

@[expose] public section
namespace Proofs.Beal.VariableR301DefectPlaces
open NumberField Polynomial VariableCover VariableLocalization
open VariableOrbitUnits (E O)
open VariableR301Centered (Good ξ t)
open VariableR301LiftAction (poly value)
open VariableR301LiftWeights (weight)
open VariableR301UnitAction (Δ b s jIndex two)
open VariableR301PlacePrime (K ι)
open VariableR301PlaceAction (σ)
open VariableR301BranchTransfer (cl)
open VariableR301Admissible (β η)
open VariableSplitSection (Extends)
open VariableExclusion (powerClass)
open scoped VariableR301GlobalField
open VariableR301DefectRotations (images)
open VariableR301DefectAway (Test Detection)
open VariableR301GlobalField (k signGal)
open VariableR301DepthChoice (I base)
open VariableCusp (Branch)
open VariableAmbient (T)
open scoped VariableAmbient VariableWitt
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

local notation "Base" => E 301

variable (M : Type) [Field M] [Finite M] [CharP M 43]
variable {m : ℕ} (hm : Good m)
variable {L : Type} [Field L] [NumberField L] [Algebra Base L]
    (τ : Gal(L/Base)) (u : Δ →* Gal(L/ℚ)) (R : Gal(L/ℚ)) (f : L →+* K)

/-- The prescribed preimage, now with a specific compatible choice of six maps. -/
def Problem (br : Branch) : Prop :=
  VariableSplitTameDefect.Solution (M := fun _ : I => T 43 M) 43 τ.toRingEquiv.toRingHom
    (cl L (η br)) (images M f R (u jIndex))
    (VariableSplitTameSign.Good 43 (algebraMap Base L (β br))
      (u jIndex).toRingEquiv.toRingHom (cl L (η br)))

omit [NumberField L] in
theorem killed {a : L} (he : a^43 = algebraMap Base L (value m)) :
    powerMap 43 (algebraMap Base L) (VariableR301Centered.T m) = 1 :=
  (VariableDetection.trivial_iff 43 (Units.map (algebraMap Base L).toMonoidHom
    (VariableDetection.asUnit Base (t m)))).mpr ⟨a,he.symm⟩

variable (i : ZMod 43 →+* M) (br : Branch)

theorem make (deg : Module.finrank Base L = 43)
    (ne : τ ≠ 1) (kill : powerMap 43 (algebraMap Base L) (VariableR301Centered.T m) = 1)
    (hj : Extends signGal (u jIndex)) (hR : Extends two R)
    (ext : ∀ x, f (algebraMap Base L x) = ι x)
    (reject : ¬ Problem M τ u R f br) :
    VariableSplitTameArithmetic.Blocked (K := fun _ : I => T 43 M) 43 (β br)
      (base i) (VariableR301Centered.T m) := by
  let l := algebraMap Base L
  let φ : k →+* L := l.comp (algebraMap k Base)
  let : Algebra k L := φ.toAlgebra
  let v := Units.map l.toMonoidHom (η br)
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,?_,τ,
    (u jIndex).toRingEquiv.toRingHom,v,images M f R (u jIndex),deg,ne,kill,?_,?_,?_,?_,reject⟩
  · exact IsScalarTower.of_algebraMap_eq fun _ => rfl
  · apply RingHom.ext
    intro x
    change u jIndex (algebraMap Base L (algebraMap k Base x)) =
      algebraMap Base L (algebraMap k Base x)
    rw [hj]
    exact congrArg (algebraMap Base L) (VariableR301GlobalField.fix x)
  · change u jIndex (algebraMap Base L (β br)) = _
    rw [hj,show signGal (β br) = -β br from
      VariableR301Admissible.jb VariableR301GlobalField.hj br,map_neg]
  · change l (((2 * β br)⁻¹)^2) = ((2 * l (β br))⁻¹)^2
    rw [map_pow,map_inv₀,map_mul,map_ofNat]
  · exact VariableR301DefectRotations.square hR hj i ext (fun _ => rfl)

/-- A contradiction from any weighted test at a compatible place. -/
def Refute (m : ℕ) (br : Branch) : Prop :=
  ∀ (A : Type) [Field A] [NumberField A] [Algebra Base A] [IsSplittingField Base A (poly m)]
    (v : Gal(A/Base)) (U : Δ →* Gal(A/ℚ)) (B : Gal(A/ℚ)) (p : A →+* K),
    (∀ d, Extends (b d) (U d)) → Extends two B →
    (∀ d, Function.Commute (U d).toRingEquiv B.toRingEquiv) →
    (∀ x, p (U s x) = σ (p x)) → Test m v U p → ¬ Problem M v U B p br

include hm in
/-- Choose the radical field once and use the tame section through the lift
at the chosen prime. The six maps restrict correctly on the fixed field. -/
theorem select (detect : Detection m) (refute : Refute M m br) :
    VariableSplitTameArithmetic.Blocked (K := fun _ : I => T 43 M) 43 (β br)
      (base i) (VariableR301Centered.T m) := by
  let A := (poly m).SplittingField
  let : NumberField A := NumberField.of_module_finite Base A
  obtain ⟨v,a,nv,na,ha,rot⟩ := VariableR301LiftAction.rotate hm A
  obtain ⟨p,S,hp,hS,comp⟩ := VariableR301PlaceEmbedding.restriction hm A
  obtain ⟨U,B,rfl,ext,hB,c,cube⟩ := VariableR301Section.system hm A hS
  have det := detect A v a U B p nv na ha rot ext hB c cube hp comp
  exact make M v U B p i br (VariableR301LiftAction.extension hm A).2.2 nv (killed ha)
    (by simpa only [VariableR301UnitAction.b_j] using ext jIndex) hB hp
    (refute A v U B p ext hB c comp det)

#print axioms killed
#print axioms make
#print axioms select

end
end Proofs.Beal.VariableR301DefectPlaces
