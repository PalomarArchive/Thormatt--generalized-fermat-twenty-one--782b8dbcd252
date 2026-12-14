module

public import Proofs.Beal.FortyOneCusp
public import Proofs.Beal.FortyOneLimits
import Mathlib.Tactic

/-! # Fixed integral corrections for the three missing powers

We first solve the linear equation in the residue field and lift its
coefficients independently. Averaging this solution with its image under
the twentieth Frobenius gives a fixed solution to the same residue equation.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneCusp

open Polynomial FortyOneWitt FortyOneLimits FortyOneGaps
open FortyOneFields (integerFrob integerFrob_involutive)
noncomputable section

abbrev frob : W[X] →+* W[X] := mapRingHom integerFrob

theorem frob_C (x : W) : frob (C x) = C (integerFrob x) := map_C ..
theorem frob_X : frob X = X := map_X _

theorem frob_involutive : Function.Involutive frob := by
  intro P
  ext i : 2
  change ((P.map integerFrob).map integerFrob).coeff i = _
  rw [coeff_map, coeff_map, integerFrob_involutive]

/-- The multiplier 4 is the inverse of 2 in the residue field. -/
def tracePoly (P : W[X]) := 4 * (P + frob P)

theorem trace_fixed (P : W[X]) : frob (tracePoly P) = tracePoly P := by
  rw [tracePoly, map_mul, map_ofNat, map_add, frob_involutive, add_comm]

variable {P Q D D₁ D₂ D₃ Δ : W[X]} {n a : ℕ}

theorem Fits.frob_map (h : Fits n a P) : Fits n a (frob P) := by
  intro i hi
  apply h i
  intro e
  apply hi
  change (P.map integerFrob).coeff i = 0
  rw [coeff_map, e, map_zero]

theorem Fits.trace (h : Fits n a P) : Fits n a (tracePoly P) := by
  simpa only [tracePoly, map_ofNat] using (h.add h.frob_map).scale 4

theorem red_trace (h : frob P = P) : red (tracePoly P) = red P := by
  rw [tracePoly, h, map_mul, map_ofNat, map_add]
  have h7 : (7:K[X]) = 0 := CharP.cast_eq_zero _ 7
  linear_combination (red P)*h7

theorem red_trace_congr (h : red P = red Q) : red (tracePoly P) = red (tracePoly Q) := by
  have hd : (7:W[X]) ∣ P-Q := by
    apply (poly_seven_dvd_iff _).mpr
    change red (P-Q) = 0
    rw [map_sub, h, sub_self]
  have hf := map_dvd frob hd
  rw [map_ofNat, map_sub, poly_seven_dvd_iff] at hf
  change red (frob P - frob Q) = 0 at hf
  rw [map_sub, sub_eq_zero] at hf
  simp only [tracePoly, map_mul, map_add, h, hf]

private theorem fits_parity {s : ℕ} {F : K[X]}
    (par : (s+a)%2 = n%2) (hf : ∀ i, F.coeff i ≠ 0 → 2*i+s+a ≤ n) :
    Fits n a (X^s * F.comp (X^2)) := by
  intro i hi
  rw [← expand_eq_comp_X_pow, coeff_X_pow_mul', coeff_expand (by decide : 0 < 2)] at hi
  split_ifs at hi with hs he
  · have := hf _ hi
    omega
  · exact (hi rfl).elim
  · exact (hi rfl).elim

theorem Fits.lift_coeffs {F : K[X]} (h : Fits n a F) : Fits n a (liftPoly F) := by
  intro i hi
  apply h i
  intro e
  exact hi (by rw [coeff_liftPoly, e, lift_zero])

private theorem trace_scalar (x : W) :
    integerFrob (4*(x+integerFrob x)) = 4*(x+integerFrob x) := by
  rw [map_mul, map_ofNat, map_add, integerFrob_involutive, add_comm]

private theorem trace_formula (x y z : W) (V A B : W[X])
    (fD : frob D = D) (f₁ : frob D₁ = D₁) (f₂ : frob D₂ = D₂) (f₃ : frob D₃ = D₃) :
    tracePoly (D*V + C x*D₁ + C y*D₂ + C z*D₃ + A + B) =
      D*tracePoly V + C (4*(x+integerFrob x))*D₁ +
      C (4*(y+integerFrob y))*D₂ + C (4*(z+integerFrob z))*D₃ +
      tracePoly A + tracePoly B := by
  simp only [tracePoly, map_add, map_mul, map_ofNat, frob_C, fD, f₁, f₂, f₃]
  ring

/-- A correction of the linearized factorization error with all scalars
and polynomial coefficients fixed by the twentieth Frobenius. -/
theorem linear_lift (hn : 6 ≤ n) (hD : (red D).Monic) (hd : (red D).natDegree = n)
    (hg : Gaps n (red D)) (h₁ : red D = (X-C 1)*red D₁)
    (h₂ : red D = (X-C 2)*red D₂) (h₃ : red D = (X-C 3)*red D₃)
    (fD : frob D = D) (f₁ : frob D₁ = D₁) (f₂ : frob D₂ = D₂) (f₃ : frob D₃ = D₃)
    (fΔ : frob Δ = Δ) :
    ∃ (x y z : W) (V P Q : W[X]),
      integerFrob x=x ∧ integerFrob y=y ∧ integerFrob z=z ∧
      frob V=V ∧ frob P=P ∧ frob Q=Q ∧ Shape n P Q ∧
      red Δ = red (D*V+C x*D₁+C y*D₂+C z*D₃+P+Q) := by
  obtain ⟨x,y,z,V,A,B,eq,hA,hB⟩ := decompose_parity hn hD hd hg h₁ h₂ h₃ (red Δ)
  let F := X^(n%2) * A.comp (X^2)
  let G := X^(1-n%2) * B.comp (X^2)
  have hF : Fits n 0 F := fits_parity (by omega) hA
  have hG : Fits n 7 G := fits_parity (by omega) hB
  have lift_eq : red Δ = red (D*liftPoly V+C (lift x)*D₁+C (lift y)*D₂+
      C (lift z)*D₃+liftPoly F+liftPoly G) := by
    have rl (T : K[X]) : red (liftPoly T) = T := residue_liftPoly T
    have rc (t : K) : red (C (lift t)) = C t := by
      change (C (lift t)).map residue = C t
      rw [map_C, residue_lift]
    simp only [map_add, map_mul, rl, rc]
    rw [add_assoc _ F G]
    exact eq
  refine ⟨_,_,_,_,_,_,trace_scalar (lift x),trace_scalar (lift y),trace_scalar (lift z),
    trace_fixed (liftPoly V),trace_fixed (liftPoly F),trace_fixed (liftPoly G),
    ⟨hF.lift_coeffs.trace,hG.lift_coeffs.trace⟩, ?_⟩
  have tr := red_trace_congr lift_eq
  rw [red_trace fΔ, trace_formula _ _ _ _ _ _ fD f₁ f₂ f₃] at tr
  exact tr

#print axioms trace_fixed
#print axioms red_trace
#print axioms linear_lift

end
end Proofs.Beal.FortyOneCusp
