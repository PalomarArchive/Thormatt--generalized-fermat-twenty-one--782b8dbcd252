module

public import Proofs.Beal.VariableLift
import Mathlib.Tactic

/-! # Initial polynomial marks

Write the vector of odd coefficients as one polynomial in X². Padding
by 2g zeros suffices to realize the tangent of any close pair.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp
open Polynomial
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

variable {R K : Type*} [CommRing R] [Field K] {π : R →+* K}
variable {q g n m r : ℕ}

def mark (g : ℕ) (v : ℕ → K) : K[X] :=
  ∑ i ∈ Finset.range g, C (v i) * X^(2*(g-1-i))

theorem mark_ext {v w : ℕ → K} (h : ∀ i < g, v i = w i) : mark g v = mark g w := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem mark_coeff (v : ℕ → K) {j : ℕ} (hj : j < g) :
    (mark g v).coeff (2*(g-1-j)) = v j := by
  rw [mark,finsetSum_coeff,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · simp
  intro i hi h
  have := Finset.mem_range.mp hi
  have ne : 2*(g-1-j) ≠ 2*(g-1-i) := by omega
  simp [ne]

theorem mark_degree (v : ℕ → K) : (mark g v).natDegree ≤ 2*(g-1) := by
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro j hj
  rw [mark,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have ne : j ≠ 2*(g-1-i) := by omega
  simp [ne]

theorem mark_add (v w : ℕ → K) :
    mark g (fun i => v i + w i) = mark g v + mark g w := by
  simp only [mark,map_add,add_mul,Finset.sum_add_distrib]

theorem mark_neg (v : ℕ → K) : mark g (fun i => -v i) = -mark g v := by
  simp only [mark,map_neg,neg_mul,Finset.sum_neg_distrib]

theorem mark_zero : mark g (fun _ => (0:K)) = 0 := by simp [mark]

theorem mark_tangent (u t : K) :
    mark g (fun j => u*t^(2*j)) * (C t^2-X^2) =
      C u * (C t^(2*g)-X^(2*g)) := by
  have e := geom_sum₂_mul (C t^2) (X^2) g
  simp only [mark,map_mul,map_pow,pow_mul, mul_assoc,← Finset.mul_sum]
  rw [e]

theorem red_C (π : R →+* K) (x : R) : red π (C x) = C (π x) := map_C ..
theorem red_X (π : R →+* K) : red π X = X := map_X _

theorem fits_term (n a j : ℕ) (c : R) (lt : j+a ≤ n) (par : (j+a)%2 = n%2) :
    Fits n a (C c * X^j) := ((fits_pow j).scale c).enlarge (by omega) (by omega)

/-- Adjust at the last digit without changing lower digits. -/
theorem adjust {G S D P Q E A B U : R[X]} {v : K[X]}
    (hπ : (q:K)=0) (hm : 1 ≤ m) (hs : Root q G S (m+1))
    (hp : Shape q n P Q) (he : D = P + S*Q + (q:R[X])^m*E)
    (hc : Shape q n A B)
    (hv : X^(q-2)*(red π E + red π D * red π U - red π A - red π B) = red π D * v) :
    ∃ P Q V E : R[X], Shape q n P Q ∧ (q:R[X]) ∣ V-1 ∧
      D*V = P + S*Q + (q:R[X])^m*E ∧ X^(q-2)*red π E = red π D*v := by
  refine ⟨P+q^m*A, Q+q^m*B, 1+q^m*U, E+D*U-A-S*B,
    ⟨hp.1.plus hc.1 _ _,hp.2.plus hc.2 _ _⟩,?_,?_,?_⟩
  · rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  · linear_combination he
  · rw [map_sub, map_mul, unit_reduction hπ hs.unit, one_mul, map_sub, map_add, map_mul]
    exact hv

theorem close_pair (hg : 2*g+1=q) (hgpos : 0<g) (hπ : (q:K)=0)
    {G : R[X]} (hm : 1 ≤ m) {t t₀ u : R} (ht : t - t₀ = (q:R)^m*u) :
    Marked π q G (X^(2*g)*(X-C t)*(X+C t₀)) (2*g+2) m
      (-mark g (fun j => π u * π t₀^(2*j))) := by
  intro S hs
  refine adjust (P := X^(2*g+2)+C (-t₀^2)*X^(2*g)) (Q := 0)
    (E := -C u*X^(2*g)*(X+C t₀)) (A := C (-u*t₀)*X^(2*g))
    (B := C (-u*t₀^(2*g))*X^1) (U := 0) hπ hm hs
    ⟨(fits_pow _).add (fits_term _ _ _ _ (by omega) (by omega)), fits_zero _ _⟩ ?_
    ⟨fits_term _ _ _ _ (by omega) (by omega), fits_term _ _ _ _ (by omega) (by omega)⟩ ?_
  · have eq := congrArg (C : R →+* R[X]) ht
    simp only [map_sub, map_mul, map_pow, map_natCast] at eq
    rw [map_neg, map_pow,pow_add]
    linear_combination -(X^(2*g)*(X+C t₀)) * eq
  · have eq : π t = π t₀ := by
      apply sub_eq_zero.mp
      rw [← map_sub, ht, map_mul, map_pow, map_natCast,hπ,zero_pow (by omega),zero_mul]
    simp only [red_C, red_X, map_sub, map_add, map_neg, map_mul, map_pow, map_zero, eq,pow_one]
    have e : (X:K[X])^(q-2)*X = X^(2*g) := by rw [← pow_succ, show q-2+1=2*g by omega]
    linear_combination -(X^(2*g))*mark_tangent (g:=g) (π u) (π t₀) +
      C (π u)*(C (π t₀)^(2*g)-X^(2*g))*e

#print axioms mark_tangent
#print axioms close_pair
end
end Proofs.Beal.VariableCusp
