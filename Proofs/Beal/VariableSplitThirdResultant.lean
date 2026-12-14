module

public import Proofs.Beal.VariableSplitThirdSteps
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic

/-! # Residues of both third-level ordinate resultants

In any commutative ring of characteristic 29 and at any t with t^28=0,
evaluate the two degree-padded resultants at the image w=1+t of the
cyclotomic generator. The quotient is specified by cross-multiplication
together with an explicit inverse of the denominator.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitThirdResultant
open Polynomial VariableSplitThirdData VariableSplitThirdPair
open VariableSplitThirdReduce VariableSplitThirdSteps
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {R : Type*} [CommRing R] [CharP R 29]

theorem root (t : R) (ht : t^28=0) : (1+t)^29=1 := by
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  rw [add_pow_char, one_pow, pow_succ, ht, zero_mul, add_zero]

omit [CharP R 29] in
theorem leading (w : R) : (poly w u₃).coeff 14 = 1 := by
  rw [poly_coeff]
  change line w [1] = 1
  simp [line]

omit [CharP R 29] in
private theorem minus_value (t : R) (ht : t^28=0) :
    line (1+t) minus.value = 1 + 20*t^26 + t^27 := by
  simp only [minus,line,List.foldr_cons,List.foldr_nil,Int.cast_neg,Int.cast_ofNat]
  linear_combination 4*ht

omit [CharP R 29] in
private theorem plus_value (t : R) (ht : t^28=0) :
    line (1+t) plus.value = 1 - (20*t^26 + t^27) := by
  simp only [plus,line,List.foldr_cons,List.foldr_nil,Int.cast_neg,Int.cast_ofNat]
  linear_combination -5*ht

theorem numerator (t : R) (ht : t^28=0) :
    resultant (poly (1+t) u₃) (poly (1+t) v₃ - 1) 14 13 = 1 + 20*t^26 + t^27 := by
  have h := sound (root t ht) u₃ v₃ (-1) minus (leading _) minus_ok
  rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg] at h
  exact h.trans (minus_value t ht)

theorem denominator (t : R) (ht : t^28=0) :
    resultant (poly (1+t) u₃) (poly (1+t) v₃ + 1) 14 13 = 1 - (20*t^26 + t^27) := by
  have h := sound (root t ht) u₃ v₃ 1 plus (leading _) plus_ok
  rw [Int.cast_one] at h
  exact h.trans (plus_value t ht)

theorem inverse (t : R) (ht : t^28=0) :
    resultant (poly (1+t) u₃) (poly (1+t) v₃ + 1) 14 13 *
    resultant (poly (1+t) u₃) (poly (1+t) v₃ - 1) 14 13 = 1 := by
  rw [numerator t ht,denominator t ht]
  linear_combination -(400*t^24 + 40*t^25 + t^26)*ht

theorem denominator_unit (t : R) (ht : t^28=0) :
    IsUnit (resultant (poly (1+t) u₃) (poly (1+t) v₃ + 1) 14 13) :=
  isUnit_iff_exists_inv.mpr ⟨_,inverse t ht⟩

theorem ratio (t : R) (ht : t^28=0) :
    resultant (poly (1+t) u₃) (poly (1+t) v₃ - 1) 14 13 =
    (1 + 11*t^26 + 2*t^27) * resultant (poly (1+t) u₃) (poly (1+t) v₃ + 1) 14 13 := by
  rw [numerator t ht,denominator t ht]
  have hp : (29:R)=0 := by simpa using CharP.cast_eq_zero R 29
  linear_combination (220*t^24 + 51*t^25 + 2*t^26)*ht + t^26*hp

#print axioms numerator
#print axioms denominator
#print axioms inverse
#print axioms denominator_unit
#print axioms ratio
end Proofs.Beal.VariableSplitThirdResultant
