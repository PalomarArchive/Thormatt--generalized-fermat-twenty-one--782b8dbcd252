module

public import Proofs.Beal.FortyOneWittPoints
public import Proofs.Beal.FortyOneGaps
import Mathlib.Tactic

/-! # Integral polynomial approximations on the cuspidal model

We use an ordinary polynomial S whose square agrees with the radicand G
to the required precision. The error in D V = P + S Q has three prescribed
Laurent coefficients after division by D. Multiplying by T^5 clears the
denominators in that prescription. Five extra zeros at infinity suffice.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneCusp
open Polynomial FortyOneWitt
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

section Shapes
variable {R : Type*} [CommRing R] {n m a b : ℕ} {P Q : R[X]}

/-- The exponents of Tⁿ times a polynomial in T⁻², with offset 7 on the
summand that has the ordinate as a factor. -/
def Fits (n a : ℕ) (P : R[X]) : Prop :=
  ∀ i, P.coeff i ≠ 0 → i + a ≤ n ∧ (i+a)%2 = n%2

theorem fits_zero (n a : ℕ) : Fits n a (0 : R[X]) := by simp [Fits]

theorem fits_const (u : R) : Fits 0 0 (C u) := by
  intro i hi
  by_cases e : i = 0
  · subst i; decide
  · simp [coeff_C,e] at hi

theorem fits_pow (n : ℕ) : Fits n 0 ((X : R[X])^n) := by
  intro i hi
  by_cases e : i = n
  · subst i; simp
  · simp [coeff_X_pow,e] at hi

theorem Fits.add (p : Fits n a P) (q : Fits n a Q) : Fits n a (P+Q) := by
  intro i hi
  by_cases h : P.coeff i = 0
  · apply q
    simpa [coeff_add,h] using hi
  exact p i h

theorem Fits.mul (p : Fits n a P) (q : Fits m b Q) : Fits (n+m) (a+b) (P*Q) := by
  intro i hi
  rw [coeff_mul] at hi
  obtain ⟨⟨j,k⟩,mem,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have eq : j+k=i := Finset.mem_antidiagonal.mp mem
  have hj := p j (left_ne_zero_of_mul h)
  have hk := q k (right_ne_zero_of_mul h)
  omega

theorem Fits.scale (p : Fits n a P) (c : R) : Fits n a (C c*P) := by
  simpa using (fits_const c).mul p

theorem Fits.enlarge (p : Fits n a P) (h : n + b ≤ m + a)
    (e : (n+b)%2 = (m+a)%2) : Fits m b P := by
  intro i hi
  have := p i hi
  omega

theorem Fits.pow (p : Fits n 0 P) (j : ℕ) : Fits (n*j) 0 (P^j) := by
  induction j with
  | zero => simpa using (fits_const (1:R))
  | succ j ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul p

theorem Fits.degree [Nontrivial R] (p : Fits n a P) : P.natDegree ≤ n := by
  by_cases h : P = 0
  · simp [h]
  have := p _ (leadingCoeff_ne_zero.mpr h)
  omega

theorem Fits.radicand (x d : R) : Fits 14 0 ((1+C x*X^2)^7+C d*X^14) := by
  have one : Fits 2 0 (1:R[X]) := by
    simpa using (fits_const (1:R)).enlarge (m:=2) (b:=0) (by decide) (by decide)
  exact ((one.add ((fits_pow 2).scale x)).pow 7).add ((fits_pow 14).scale d)

def Shape (n : ℕ) (P Q : R[X]) : Prop := Fits n 0 P ∧ Fits n 7 Q

variable {P' Q' G : R[X]}

theorem Shape.mul (p : Shape n P Q) (q : Shape m P' Q') (g : Fits 14 0 G) :
    Shape (n+m) (P*P'+G*(Q*Q')) (P*Q'+Q*P') := by
  refine ⟨(p.1.mul q.1).add ?_,(p.1.mul q.2).add (p.2.mul q.1)⟩
  exact (g.mul (p.2.mul q.2)).enlarge (by omega) (by omega)

theorem Shape.gaps (p : Shape n P Q) (hn : 6 ≤ n) :
    ∀ i, (P+Q).coeff i ≠ 0 → i ≤ n ∧ (i = n-1 ∨ i = n-3 ∨ i = n-5 → False) := by
  intro i h
  by_cases e : P.coeff i = 0
  · have := p.2 i (by simpa [coeff_add,e] using h)
    omega
  have := p.1 i e
  omega

end Shapes

section Approximation
abbrev red : W[X] →+* K[X] := mapRingHom residue

theorem red_seven : red 7 = 0 := by
  rw [map_ofNat]
  exact CharP.cast_eq_zero _ 7

structure Root (G S : W[X]) (a : ℕ) : Prop where
  unit : (7 : W[X]) ∣ S - 1
  square : (7 : W[X])^a ∣ S^2 - G

variable {G S D D' : W[X]} {a n m : ℕ} {v w : K[X]}

theorem Root.reduce (s : Root G S a) (b : ℕ) (le : b ≤ a) : Root G S b :=
  ⟨s.unit,(pow_dvd_pow _ le).trans s.square⟩

theorem Root.residue (s : Root G S a) : red S = 1 := by
  obtain ⟨t,ht⟩ := s.unit
  have h := congrArg red ht
  simpa only [map_sub,map_one,map_mul,red_seven,zero_mul,sub_eq_zero] using h

/-- D is a product of monic linear parameter factors. A mark v records
the error divided by D at the next digit, as v/T⁵. -/
def Marked (G D : W[X]) (n a : ℕ) (v : K[X]) : Prop :=
  ∀ S : W[X], Root G S (a+1) →
    ∃ P Q V E : W[X], Shape n P Q ∧ 7 ∣ V-1 ∧
      D*V = P+S*Q + 7^a*E ∧ X^5*red E = red D*v

theorem unit_reduction {V : W[X]} (h : (7:W[X]) ∣ V-1) : red V = 1 := by
  obtain ⟨t,ht⟩ := h
  simpa only [map_sub,map_one,map_mul,red_seven,zero_mul,sub_eq_zero] using congrArg red ht

theorem unit_mul {V U : W[X]} (h : (7:W[X]) ∣ V-1) (k : (7:W[X]) ∣ U-1) :
    (7:W[X]) ∣ V*U-1 := by
  rw [show V*U-1=(V-1)*U+(U-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) k

theorem Marked.mul (p : Marked G D n a v) (q : Marked G D' m a w)
    (g : Fits 14 0 G) (ha : 1 ≤ a) : Marked G (D*D') (n+m) a (v+w) := by
  intro S hs
  obtain ⟨P,Q,V,E,f,hV,e,mark⟩ := p S hs
  obtain ⟨R,T,U,F,l,hU,r,mark'⟩ := q S hs
  obtain ⟨z,hz⟩ := hs.square
  let err := E*(D'*U) + F*(D*V) - 7^a*(E*F) + 7*z*(Q*T)
  refine ⟨_,_,V*U,err,f.mul l g,unit_mul hV hU,?_,?_⟩
  · rw [mul_mul_mul_comm D, e, r]
    simp only [err,e,r]
    rw [pow_succ] at hz
    linear_combination Q*T*hz
  · have za : red (7^a) = 0 := by rw [map_pow,red_seven,zero_pow (by omega)]
    simp only [err,map_add,map_sub,map_mul,za,red_seven,unit_reduction hV,unit_reduction hU,
      zero_mul,sub_zero,add_zero,mul_one]
    linear_combination red D' * mark + red D * mark'

#print axioms Shape.mul
#print axioms Marked.mul

end Approximation
end
end Proofs.Beal.FortyOneCusp
