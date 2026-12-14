module

public import Proofs.Beal.VariableCusp
public import Proofs.Beal.VariableGaps
import Mathlib.Algebra.Polynomial.Lifts

/-! # Linear correction over an arbitrary coefficient ring

A surjective map to the residue field lifts any polynomial with its
support unchanged. This preserves the two required degree and parity
constraints. The quotient corrections can therefore all be chosen in
the starting ring.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp

open Polynomial VariableGaps
noncomputable section

section Reduction
variable {R K : Type*} [CommRing R] [CommRing K] {π : R →+* K}
variable {q g n a r : ℕ} {D P Q E S V : R[X]}

theorem poly_dvd_iff (ker : ∀ x, π x = 0 ↔ (q:R) ∣ x) (D : R[X]) :
    (q:R[X]) ∣ D ↔ red π D = 0 := by
  have h : (q:R[X]) ∣ D ↔ ∀ i, (q:R) ∣ D.coeff i := by
    simpa only [map_natCast] using C_dvd_iff_dvd_coeff (q:R) D
  rw [h]
  change _ ↔ D.map π = 0
  simp only [← ker]
  constructor
  · intro e
    ext i : 2
    rw [coeff_map, e, coeff_zero]
  · intro e i
    rw [← coeff_map, e, coeff_zero]

/-- The coefficients of a lift can be kept zero outside the allowed
parity and degree bounds. -/
theorem Fits.lift_coeffs {F : K[X]} (hf : Fits n a F) (surj : Function.Surjective π) :
    ∃ P : R[X], Fits n a P ∧ red π P = F := by
  obtain ⟨P,hP,hs⟩ := exists_support_eq_of_mem_lifts (mem_lifts_of_surjective surj F)
  refine ⟨P, ?_, hP⟩
  intro i hi
  apply hf i
  rw [← mem_support_iff, ← hs]
  exact mem_support_iff.mpr hi

theorem Shape.reduced_gaps (sh : Shape q n P Q) (hg : 2*g + 1 = q) (hn : 2*g ≤ n) :
    ∀ i : ℕ, i < g → (red π (P+Q)).coeff (n-(2*i+1)) = 0 := by
  intro i hi
  change ((P+Q).map π).coeff _ = 0
  rw [coeff_map, sh.gaps (by omega) i (by omega), map_zero]

end Reduction

variable {R K : Type*} [CommRing R] [Field K] {π : R →+* K}
variable {q g n a r : ℕ} {D P Q E S V : R[X]}

theorem gaps_of_error (hg : 2*g+1 = q) (hπ : (q:K) = 0) (hn : 2*g ≤ n) (hr : 1 ≤ r)
    (h : D*V = P+S*Q+(q:R[X])^r*E) (shape : Shape q n P Q)
    (unit : (q:R[X]) ∣ V-1) (s : (q:R[X]) ∣ S-1) : Gaps g n (red π D) := by
  have e := congrArg (red π) h
  simp only [map_mul,map_add,map_pow,red_q hπ,zero_pow (show r≠0 by omega),
    zero_mul,add_zero,unit_reduction hπ unit,unit_reduction hπ s,one_mul,mul_one] at e
  rw [e,← map_add]
  exact shape.reduced_gaps hg hn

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

/-- Simultaneously lift the g point corrections and the two polynomial
parities in arbitrary odd degree. -/
theorem linear_lift (hg : 2*g+1 = q) (hgpos : 0 < g) (surj : Function.Surjective π)
    (hn : 2*g ≤ n) (hD : (red π D).Monic) (hd : (red π D).natDegree = n)
    (gap : Gaps g n (red π D)) (a : Fin g → K) (Dᵢ : Fin g → R[X])
    (ha : Function.Injective (fun i => (a i)^2))
    (hq : ∀ i, red π D = (X-C (a i))*red π (Dᵢ i)) (Δ : R[X]) :
    ∃ (x : Fin g → R) (V P Q : R[X]), Shape q n P Q ∧
      red π Δ = red π (D*V + (∑ i, C (x i)*Dᵢ i) + P + Q) := by
  obtain ⟨c,U,A,B,eq,hA,hB⟩ := decompose_parity hn hgpos hD hd gap a
    (fun i => red π (Dᵢ i)) ha hq (red π Δ)
  have hF : Fits n 0 (X^(n%2)*A.comp (X^2)) := fits_parity (by omega) hA
  have hG : Fits n q (X^(1-n%2)*B.comp (X^2)) := fits_parity (by omega) (by rwa [← hg])
  obtain ⟨P,hP,p⟩ := hF.lift_coeffs surj
  obtain ⟨Q,hQ,u⟩ := hG.lift_coeffs surj
  obtain ⟨V,hV⟩ := Polynomial.map_surjective π surj U
  choose x hx using (fun i => surj (c i))
  refine ⟨x,V,P,Q,⟨hP,hQ⟩,?_⟩
  have liftV : red π V = U := hV
  have liftC (i : Fin g) : red π (C (x i)) = C (c i) := by
    change (C (x i)).map π = _
    rw [map_C,hx]
  simp only [map_add,map_mul,map_sum,liftC,liftV,p,u]
  rw [add_assoc _ (X^(n%2)*A.comp (X^2))]
  exact eq

#print axioms poly_dvd_iff
#print axioms Fits.lift_coeffs
#print axioms gaps_of_error
#print axioms linear_lift

end
end Proofs.Beal.VariableCusp
