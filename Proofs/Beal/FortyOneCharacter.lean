module

public import Mathlib.Tactic

/-! # The three genus-three tangent tests at (41,41,7)

The coordinates are scaled by powers of the seventh root of the branch
parameter. An integral combination can have arbitrarily many terms.
The proof excludes a zero signed digit using just the first coordinate and
the sum of the three coordinates. It works over any field of characteristic
seven containing the chosen root, including further residue extensions.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneCharacter

inductive Branch where
  | axis
  | unramified
  | ramified

variable {K : Type*} [Field K] [CharP K 7]

def ratio (w : K) : K := (1 + w) / (1 - w)

/-- The Witt digit of β, multiplied by r⁶ to clear the negative powers. -/
def digitNumerator {R : Type*} [CommRing R] (br : Branch) (r : R) : R :=
  let common := 1 + 5*r^2 + 3*r^4
  let correction := 4*r^8 + 2*r^10 + 6*r^12
  match br with
  | .axis => common
  | .unramified => common + 5*r^6 + correction
  | .ramified => common + r^6 + correction

def firstTarget (br : Branch) (r : K) : K :=
  match br with
  | .axis => 2*r / (1-r^2)^6
  | .unramified => 3*r
  | .ramified => r

def sumFactor (br : Branch) (r : K) : K :=
  match br with
  | .axis => 1+r^2+r^4
  | _ => 1

private def clearingFactor (br : Branch) (r : K) : K :=
  match br with
  | .axis => (1-r^2)^36
  | _ => 1

omit [CharP K 7] in
private theorem ratio_relation {w : K} (hw : IsPrimitiveRoot w 41) :
    (ratio w+1)^41 = (ratio w-1)^41 := by
  have hw1 := sub_ne_zero.mpr (hw.ne_one (by decide)).symm
  have eq : ratio w-1 = w*(ratio w+1) := by
    unfold ratio
    field_simp
    ring
  rw [eq, mul_pow, hw.pow_eq_one, one_mul]

private theorem ratio_units {w : K} (hw : IsPrimitiveRoot w 41) :
    ratio w ≠ 0 ∧ 1-(ratio w)^2 ≠ 0 := by
  have hw1 := sub_ne_zero.mpr (hw.ne_one (by decide)).symm
  have hw0 := hw.ne_zero (by decide : 41 ≠ 0)
  have hw2 : w^2 ≠ 1 := mt (hw.pow_eq_one_iff_dvd 2).mp (by decide)
  unfold ratio
  constructor
  · exact div_ne_zero (by grind) hw1
  · intro he
    field_simp at he
    grind

set_option maxHeartbeats 1600000 in
private theorem resultant {r : K} (hr : (r+1)^41 = (r-1)^41) (br : Branch) :
    let S := digitNumerator br r - 2*r^6
    let A := sumFactor br r
    (S+r^6*A)^7 ≠ A*S^6*clearingFactor br r := by
  cases br <;> simp only [digitNumerator, sumFactor, clearingFactor] <;> grind only

private theorem clear_target {r a : K} (hr : 1-r^2 ≠ 0) (ha : a^6 = 1)
    (br : Branch) :
    (a * firstTarget br r)^6 * clearingFactor br r = r^6 := by
  rw [mul_pow, ha, one_mul]
  cases br <;> simp only [firstTarget, clearingFactor]
  · field_simp
    grind
  · grind
  · ring

/-- Eliminate the Artin–Schreier variable without dividing by the torsion digit. -/
theorem obstruction {w a E G : K} (hw : IsPrimitiveRoot w 41) (ha : a^6 = 1)
    (br : Branch) (hE : E * ratio w ^ 6 = digitNumerator br (ratio w))
    (hG : G - G^7 = a * firstTarget br (ratio w)) :
    (E-2)*G^7 ≠ a * firstTarget br (ratio w) * sumFactor br (ratio w) := by
  let r := ratio w
  let S := digitNumerator br r - 2*r^6
  let A := sumFactor br r
  let b := a * firstTarget br r
  have hu := ratio_units hw
  have scale : b^6 * clearingFactor br r = r^6 := clear_target hu.2 ha br
  have nz : r ≠ 0 := hu.1
  have bn : b ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide), zero_mul] at scale
    exact pow_ne_zero 6 nz scale.symm
  have hs : S = (E-2)*r^6 := by
    change E*r^6 = digitNumerator br r at hE
    unfold S
    rw [← hE]
    ring
  change G-G^7 = b at hG
  change (E-2)*G^7 ≠ b*A
  intro h
  have h₁ : (S+r^6*A)*b = S*G := by
    rw [hs]
    linear_combination -(E-2)*r^6*hG - r^6*h
  have h₂ : (S+r^6*A)^7 * b^6 = A*S^6*r^6 := by
    apply mul_right_cancel₀ bn
    calc
      _ = ((S+r^6*A)*b)^7 := by ring
      _ = S^6 * (r^6*((E-2)*G^7)) := by rw [h₁, hs]; ring
      _ = _ := by rw [h]; ring
  apply resultant (ratio_relation hw) br
  change (S+r^6*A)^7 = A*S^6*clearingFactor br r
  apply mul_right_cancel₀ (pow_ne_zero 6 nz)
  calc
    _ = ((S+r^6*A)^7 * b^6)*clearingFactor br r := by rw [mul_assoc, scale]
    _ = _ := by rw [h₂]; ring

/-- The scaled logarithm coordinates, using 1/3 = 5 and 1/5 = 3 in 𝔽₇. -/
def first (x : K) : K := x - x^7
def third (x : K) : K := 5 * (x^3 - x^7)
def fifth (x : K) : K := 3 * (x^5 - x^7)

def signedDigit {R : Type*} [CommRing R] (E x : R) : R :=
  -2*(x+5*x^3+3*x^5) + 2*E*x^7

variable {ι : Type*} (t : Finset ι) (weight : ι → ℤ) (x : ι → K)

def combine (f : K → K) : K := ∑ i ∈ t, (weight i : K) * f (x i)

private theorem combine_pow :
    combine t weight x (fun y => y^7) = (combine t weight x id)^7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  unfold combine
  rw [sum_pow_char]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mul_pow, show (weight i : K)^7 = weight i from map_intCast (frobenius K 7) (weight i)]
    rfl

/-- Every weighted sample realizing a divided tangent has nonzero signed digit. -/
theorem nonzero_combination {w a E : K} (hw : IsPrimitiveRoot w 41) (ha : a^6 = 1)
    (br : Branch) (hE : E * ratio w ^ 6 = digitNumerator br (ratio w))
    (hfirst : combine t weight x first = a * firstTarget br (ratio w))
    (htotal : combine t weight x first + combine t weight x third + combine t weight x fifth =
      a * firstTarget br (ratio w) * sumFactor br (ratio w)) :
    combine t weight x (signedDigit E) ≠ 0 := by
  have hG : combine t weight x id - (combine t weight x id)^7 =
      a * firstTarget br (ratio w) := by
    rw [← combine_pow, ← hfirst]
    simp only [combine, first, id_eq, mul_sub, Finset.sum_sub_distrib]
  apply mt (fun hz => ?_) (obstruction hw ha br hE hG)
  rw [← htotal, ← combine_pow]
  have eq : combine t weight x (signedDigit E) =
      2 * ((E-2) * combine t weight x (fun y => y^7) -
        (combine t weight x first + combine t weight x third + combine t weight x fifth)) := by
    simp only [combine, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold signedDigit first third fifth
    grind only
  rw [hz] at eq
  grind only

end Proofs.Beal.FortyOneCharacter

#print axioms Proofs.Beal.FortyOneCharacter.obstruction
#print axioms Proofs.Beal.FortyOneCharacter.nonzero_combination
