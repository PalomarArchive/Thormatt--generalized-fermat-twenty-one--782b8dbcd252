module

public import Proofs.Beal.VariableR301PlaceWitt
public import Proofs.Beal.VariableR301DepthChoice
public import Proofs.Beal.VariableR301PlaceEmbedding
import Mathlib.Tactic

/-! # The six restrictions of a single embedding at the prime over four -/

@[expose] public section
namespace Proofs.Beal.VariableR301DefectRotations
open NumberField
open VariableOrbitUnits (E)
open VariableR301UnitAction (two two_z two_ξ)
open VariableR301GlobalField (k h signGal)
open VariableR301Admissible (z ξ hz)
open VariableR301DepthChoice (I loc base loc_eq)
open VariableR301PlacePrime (K ι)
open VariableR301PlaceWitt (g rotated)
open VariableSplitSection (Extends)
open VariableAmbient (T)
open scoped VariableR301GlobalField VariableAmbient VariableWitt
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

local notation "Base" => E 301

/-- The seventh-root exponents in index order are 1, 2, −4, 4, −2, −1. -/
def twists {G : Type*} [Monoid G] (R J : G) : I → G := ![1,R,J*(R*R),R*R,J*R,J]

theorem powers (a : I) :
    twists two signGal a z = z^(a.val+1) ∧ twists two signGal a ξ = ξ := by
  have jz : signGal z = z^6 := by
    have hi : z^6 = z⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [←pow_succ]
      exact hz.pow_eq_one
    rw [hi]
    exact VariableR301Admissible.jz VariableR301GlobalField.hj
  have jξ : signGal ξ = ξ := VariableR301Admissible.fix VariableR301GlobalField.hj
  fin_cases a
  · exact ⟨(pow_one z).symm,rfl⟩
  · exact ⟨two_z,two_ξ⟩
  · change signGal (two (two z)) = z^3 ∧ signGal (two (two ξ))=ξ
    rw [two_z,map_pow,two_z,map_pow,map_pow,jz,←pow_mul,←pow_mul,two_ξ,two_ξ,jξ]
    exact ⟨pow_eq_pow_of_modEq (by decide) hz.pow_eq_one,rfl⟩
  · change two (two z) = z^4 ∧ two (two ξ)=ξ
    rw [two_z,map_pow,two_z,←pow_mul,two_ξ,two_ξ]
    exact ⟨rfl,rfl⟩
  · change signGal (two z) = z^5 ∧ signGal (two ξ)=ξ
    rw [two_z,map_pow,jz,←pow_mul,two_ξ,jξ]
    exact ⟨pow_eq_pow_of_modEq (by decide) hz.pow_eq_one,rfl⟩
  · exact ⟨jz,jξ⟩

variable {L : Type} [Field L] [NumberField L] [Algebra Base L]
    {R J : Gal(L/ℚ)} (hR : Extends two R) (hJ : Extends signGal J)

include hR hJ in
theorem lifts (a : I) : Extends (twists two signGal a) (twists R J a) := by
  fin_cases a
  · exact fun _ => rfl
  · exact hR
  · exact hJ.mul (hR.mul hR)
  · exact hR.mul hR
  · exact hJ.mul hR
  · exact hJ

variable {M : Type} [Field M] [Finite M] [CharP M 43] (i : ZMod 43 →+* M)
    {f : L →+* K} (ext : ∀ x, f (algebraMap Base L x) = ι x)

abbrev images (M : Type) [Field M] [Finite M] [CharP M 43] (f : L →+* K)
    (R J : Gal(L/ℚ)) (a : I) : L →+* T 43 M :=
  ((g M).comp f).comp (twists R J a).toRingEquiv.toRingHom

include ext hR hJ

theorem above (a : I) (x : Base) :
    images M f R J a (algebraMap Base L x) = loc i a x := by
  change g M (f (twists R J a (algebraMap Base L x))) = _
  rw [lifts hR hJ a,ext,loc_eq i a]
  have hn : (a.val+1).Coprime 7 := (show ∀ j : I, (j.val+1).Coprime 7 by decide) a
  exact rotated M _ hn (twists two signGal a).toRingEquiv.toRingHom
    (powers a).1 (powers a).2 x

theorem square [Algebra k L]
    (tower : ∀ x, algebraMap k L x = algebraMap Base L (algebraMap k Base x)) (a : I) :
    (images M f R J a).comp (algebraMap k L) = base i a := by
  apply RingHom.ext
  intro x
  rw [RingHom.comp_apply,tower,above hR hJ i ext]
  rfl

#print axioms powers
#print axioms lifts
#print axioms above
#print axioms square

end
end Proofs.Beal.VariableR301DefectRotations
