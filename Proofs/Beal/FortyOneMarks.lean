module

public import Proofs.Beal.FortyOneCusp
import Proofs.Beal.FortyOnePrimitives
import Mathlib.Tactic

/-! # Initial errors in the polynomial division on the septic cusp

The three odd Laurent coefficients give a polynomial mark after multiplying
by X⁵. Six extra factors at the zero parameter make the normalizations
polynomial and leave the parity of the original number of points unchanged.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneMarks

open Polynomial FortyOneWitt FortyOneCusp
open FortyOnePrimitives (diskH translated_square)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

def mark (x y z : K) : K[X] := C x * X^4 + C y * X^2 + C z

private theorem red_C (x : W) : red (C x) = C (residue x) := map_C ..
private theorem red_X : red X = X := map_X _

/-- Corrections to P,Q and V may be chosen independently at the current digit. -/
private theorem adjust {G S D P Q E A B U : W[X]} {n a : ℕ} {v : K[X]}
    (ha : 1 ≤ a) (hs : Root G S (a+1))
    (hp : Shape n P Q) (he : D = P + S*Q + 7^a*E)
    (hc : Shape n A B)
    (hm : X^5*(red E + red D * red U - red A - red B) = red D * v) :
    ∃ P Q V E : W[X], Shape n P Q ∧ 7 ∣ V-1 ∧
      D*V = P + S*Q + 7^a*E ∧ X^5*red E = red D*v := by
  refine ⟨P+7^a*A, Q+7^a*B, 1+7^a*U, E+D*U-A-S*B, ⟨hp.1.add ?_,hp.2.add ?_⟩, ?_, ?_, ?_⟩
  · simpa only [map_pow, map_ofNat] using hc.1.scale ((7:W)^a)
  · simpa only [map_pow, map_ofNat] using hc.2.scale ((7:W)^a)
  · rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  · linear_combination he
  · rw [map_sub, map_mul, hs.residue, one_mul, map_sub, map_add, map_mul]
    exact hm

private theorem fits_term (n a j : ℕ) (c : W) (lt : j+a ≤ n) (par : (j+a)%2 = n%2) :
    Fits n a (C c * X^j) :=
  ((fits_pow j).scale c).enlarge (by omega) (by omega)

/-- A pair differing by 7ᵐr has the negative of its three tangent coordinates. -/
theorem close_pair {G : W[X]} {m : ℕ} (hm : 1 ≤ m) {t t₀ r : W}
    (ht : t - t₀ = 7^m*r) :
    Marked G (X^6*(X-C t)*(X+C t₀)) 8 m
      (-mark (residue r) (residue r * residue t₀^2) (residue r * residue t₀^4)) := by
  intro S hs
  refine adjust (P := X^8+C (-t₀^2)*X^6) (Q := 0) (E := -C r*X^6*(X+C t₀))
    (A := C (-r*t₀)*X^6) (B := C (-r*t₀^6)*X^1) (U := 0) hm hs
    ⟨(fits_pow 8).add (fits_term _ _ _ _ (by decide) (by decide)), fits_zero _ _⟩ ?_
    ⟨fits_term _ _ _ _ (by decide) (by decide), fits_term _ _ _ _ (by decide) (by decide)⟩ ?_
  · have eq := congrArg (C : W →+* W[X]) ht
    simp only [map_sub, map_mul, map_pow, map_ofNat] at eq
    rw [map_neg, map_pow]
    linear_combination -(X^6*(X+C t₀)) * eq
  · have eq : residue t = residue t₀ := by
      apply sub_eq_zero.mp
      rw [← map_sub, ht, map_mul, map_pow, map_ofNat,
        show (7:K)=0 from CharP.cast_eq_zero K 7, zero_pow (by omega), zero_mul]
    simp only [mark, red_C, red_X, map_sub, map_add, map_neg, map_mul, map_pow, map_zero, eq]
    ring

private def low (x : W) : W[X] :=
  C (5*x^3)*X^4 + C (3*x^2)*X^2 + C x

private def tail (x h : W) : W[X] :=
  C (5*x^4)*X^1 + C (3*x^5)*X^3 + C (x^6)*X^5 + C h*X^7

private theorem split_H (x h : W) : diskH x h = X^2*low x + X^7*tail x h := by
  unfold diskH low tail
  ring

private def oddPart (t : W) : W[X] :=
  C (3*t^2)*X^5 + C (5*t^4)*X^3 + C (t^6)*X^1

private def evenPart (t : W) : W[X] :=
  C (-t)*X^4 + C (-5*t^3)*X^2 + C (-3*t^5)

private def leading (x t : W) : W[X] := evenPart t + C (4*t^7)*low x
private def high (x h t : W) : W[X] := C (4*t^7)*tail x h

private theorem fits_odd (t : W) : Fits 7 0 (oddPart t) := by
  unfold oddPart
  repeat' first | apply Fits.add | exact fits_term _ _ _ _ (by decide) (by decide)

private theorem fits_high (x h t : W) : Fits 7 0 (high x h t) := by
  apply Fits.scale
  unfold tail
  repeat' first | apply Fits.add | exact fits_term _ _ _ _ (by decide) (by decide)

private theorem fits_leading (x t : W) : Fits 4 0 (leading x t) := by
  apply Fits.add
  · unfold evenPart
    exact ((fits_term _ _ _ _ (by decide) (by decide)).add
      (fits_term _ _ _ _ (by decide) (by decide))).add
      ((fits_const _).enlarge (by decide) (by decide))
  · apply Fits.scale
    unfold low
    exact ((fits_term _ _ _ _ (by decide) (by decide)).add
      (fits_term _ _ _ _ (by decide) (by decide))).add
      ((fits_const _).enlarge (by decide) (by decide))

private theorem leading_red (x t : W) :
    let u := residue t
    let z := residue x
    red (leading x t) =
      -mark (u+z^3*u^7) (5*(u^3-z^2*u^7)) (3*(u^5+z*u^7)) := by
  simp only [leading, evenPart, low, mark, red_C, red_X, map_sub, map_add, map_neg,
    map_mul, map_pow, map_ofNat]
  have h7 : (7:K[X]) = 0 := CharP.cast_eq_zero _ 7
  linear_combination (3*C (residue x)^3*C (residue t)^7*X^4 +
    C (residue x)^2*C (residue t)^7*X^2 + C (residue x)*C (residue t)^7) * h7

private theorem root_digit (x d h : W) (hd : 7*h=x^7+d) {S : W[X]}
    (hs : Root ((1+C x*X^2)^7+C d*X^14) S 2) :
    ∃ k : W[X], S = 1+7*k ∧ red k = 4*red (diskH x h) := by
  obtain ⟨k,hk⟩ := hs.unit
  have eq : S = 1+7*k := by linear_combination hk
  refine ⟨k, eq, ?_⟩
  obtain ⟨b,hb⟩ := hs.square
  rw [translated_square x h d hd, eq] at hb
  have step : 2*k - diskH x h = 7*(b - k^2) := by
    apply mul_left_cancel₀ (by norm_num : (7:W[X]) ≠ 0)
    linear_combination hb
  have e := congrArg red step
  rw [map_sub, map_mul, map_ofNat, map_mul, red_seven, zero_mul] at e
  have h7 : (7:K[X]) = 0 := CharP.cast_eq_zero _ 7
  linear_combination 4*e - (red k)*h7

private def err (t : W) (k : W[X]) : W[X] :=
  X^6*(X^2*evenPart t + oddPart t + C (t^7)*k)

private theorem err_red (x h t : W) {k : W[X]} (hk : red k = 4*red (diskH x h)) :
    red (err t k) = X^6*(X^2*red (leading x t) + red (oddPart t) + X^7*red (high x h t)) := by
  simp only [err, leading, high, map_add, map_mul, map_pow, map_ofNat, red_X, hk, split_H]
  ring

private def correction (x h t : W) : W[X] :=
  X^6*oddPart t + C (t^7)*(X^6*high x h t + X^1*leading x t)

private theorem fits_correction (x h t : W) : Fits 13 0 (correction x h t) := by
  have small : Fits 5 0 (X^1*leading x t) := (fits_pow 1).mul (fits_leading x t)
  exact ((fits_pow 6).mul (fits_odd t)).add
    ((((fits_pow 6).mul (fits_high x h t)).add
      (small.enlarge (by decide) (by decide))).scale _)

/-- Seven copies of a point, after correction of the two parity components
and the polynomial multiplier, recover the three cusp moments. -/
theorem seven (x d h : W) (hd : 7*h=x^7+d) (t : W) :
    let u := residue t
    let z := residue x
    Marked ((1+C x*X^2)^7+C d*X^14) (X^6*(X-C t)^7) 13 1
      (-mark (u+z^3*u^7) (5*(u^3-z^2*u^7)) (3*(u^5+z*u^7))) := by
  intro u z S hs
  obtain ⟨k, eq, hk⟩ := root_digit x d h hd hs
  refine adjust (P := X^13) (Q := C (-t^7)*X^6) (E := err t k)
    (A := correction x h t) (B := 0) (U := -high x h t) (by decide) hs
    ⟨fits_pow 13, fits_term _ _ _ _ (by decide) (by decide)⟩ ?_
    ⟨fits_correction x h t, fits_zero _ _⟩ ?_
  · simp only [eq, err, evenPart, oddPart, map_mul, map_pow, map_neg, map_ofNat]
    ring
  · rw [← leading_red x t, err_red x h t hk]
    simp only [correction, map_mul, map_pow, map_add, map_neg, map_zero, map_sub, red_X, red_C]
    rw [sub_pow_char]
    ring

#print axioms close_pair
#print axioms seven

end
end Proofs.Beal.FortyOneMarks
