module

public import Proofs.Beal.VariablePlace

/-! # One global point class for every local disk

The affine point determines its ideal before the choice of a local field.
Infinity contributes the identity. Taking the quotient for a fixed pair
of points thus gives a single global class at all the places used for
simultaneous saturation.
-/

@[expose] public section
namespace Proofs.Beal.VariableDescent
open VariableCover VariableLocalization VariableCusp
noncomputable section

variable {q : ℕ} [NeZero q] {B k : Type*} [Field B] [Field k]
    {e : B} {P : Option (B × B)}

/-- The class associated to the base change of the point along `real`. -/
def globalPointClass (real : B →+* k) [IsDedekindDomain (Cover q (real e))]
    (onP : OnCurve q e P) : ClassGroup (Cover q (real e)) := by
  cases P with
  | none => exact 1
  | some P =>
    obtain ⟨a,b⟩ := P
    change a^q = b^2-e at onP
    exact pointIdealClass (real a) (real b) (by rw [← map_pow, onP, map_sub, map_pow])

/-- Every local representative of this point has the same global preimage. -/
theorem globalPointClass_map {l R : Type*} [Field l] [CommRing R]
    (real : B →+* k) (i : k →+* l) {ι : R →+* l}
    {x d t : R} {S : R → R} (hι : Function.Injective ι)
    (hi : i (real e) = ι d)
    [IsDedekindDomain (Cover q (real e))] [IsDedekindDomain (Cover q (ι d))]
    (hs : ∀ y, (S y)^2 = (radicand q x d).eval y)
    (onP : OnCurve q e P) (rep : Represents q ι (i.comp real) x S t P) :
    classMap q i hi (globalPointClass real onP) = pointClass hι hs t := by
  cases P with
  | none =>
    change t = 0 at rep
    change classMap q i hi 1 = _
    rw [map_one, rep, pointClass_zero]
  | some P =>
    obtain ⟨a,b⟩ := P
    change a^q = b^2-e at onP
    obtain ⟨ht,ha,hb⟩ := rep
    have eq : (real a)^q = (real b)^2-real e := by rw [← map_pow, onP, map_sub, map_pow]
    rw [pointClass_of_ne hι hs ht]
    exact point_class_map q i hi _ _ eq _ _ (point_curve hι hs ht) ha hb

#print axioms globalPointClass
#print axioms globalPointClass_map

end
end Proofs.Beal.VariableDescent
