module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

/-! # Polynomial approximations on the odd-degree cuspidal model

Work over an arbitrary commutative coefficient ring. The polynomial
radicand has degree at most 2q, and the odd summand has offset q.
Reduction only needs to kill q. The order of the pole used to encode
the first error can be chosen independently of the precision.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp
open Polynomial
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

section Shapes
variable {R : Type*} [CommRing R] {n m a b : ℕ} {P Q : R[X]}

/-- The exponents of Tⁿ times a polynomial in T⁻², with offset q on the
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

variable {q : ℕ}

theorem Fits.radicand (x d : R) : Fits (2*q) 0 ((1+C x*X^2)^q+C d*X^(2*q)) := by
  have one : Fits 2 0 (1:R[X]) := by
    simpa using (fits_const (1:R)).enlarge (m:=2) (b:=0) (by decide) (by decide)
  exact ((one.add ((fits_pow 2).scale x)).pow q).add ((fits_pow _).scale d)

def Shape (q n : ℕ) (P Q : R[X]) : Prop := Fits n 0 P ∧ Fits n q Q

variable {P' Q' G : R[X]}

theorem Shape.mul (p : Shape q n P Q) (f : Shape q m P' Q') (g : Fits (2*q) 0 G) :
    Shape q (n+m) (P*P'+G*(Q*Q')) (P*Q'+Q*P') := by
  refine ⟨(p.1.mul f.1).add ?_,?_⟩
  · exact (g.mul (p.2.mul f.2)).enlarge (by omega) (by omega)
  · exact (show Fits (n+m) q (P*Q') by simpa using p.1.mul f.2).add (p.2.mul f.1)

theorem Shape.gaps (p : Shape q n P Q) (hn : q ≤ n+1) (i : ℕ) (hi : 2*i+1 < q) :
    (P+Q).coeff (n-(2*i+1)) = 0 := by
  rw [coeff_add]
  have hp : P.coeff (n-(2*i+1)) = 0 := by
    by_contra h
    have := p.1 _ h
    omega
  have hq : Q.coeff (n-(2*i+1)) = 0 := by
    by_contra h
    have := p.2 _ h
    omega
  rw [hp,hq,add_zero]

end Shapes

variable {R K : Type*} [CommRing R] [CommRing K]
variable {q a m n : ℕ} {G S D D' P Q : R[X]} {v w : K[X]}

structure Root (q : ℕ) (G S : R[X]) (a : ℕ) : Prop where
  unit : (q:R[X]) ∣ S - 1
  square : (q:R[X])^a ∣ S^2 - G

theorem Root.reduce (s : Root q G S a) (b : ℕ) (le : b ≤ a) : Root q G S b :=
  ⟨s.unit,(pow_dvd_pow _ le).trans s.square⟩

theorem unit_mul {V U : R[X]} (h : (q:R[X]) ∣ V-1) (k : (q:R[X]) ∣ U-1) :
    (q:R[X]) ∣ V*U-1 := by
  rw [show V*U-1=(V-1)*U+(U-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) k

theorem unit_pow {V : R[X]} (u : (q:R[X]) ∣ V-1) (j : ℕ) :
    (q:R[X]) ∣ V^j-1 := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; exact unit_mul ih u

/-- For every odd q, including nonprimes, the next digit is exact even
when the starting precision is one. -/
theorem odd_step (hq : Odd q) (x y : R) (ha : 1 ≤ a) :
    ∃ z : R, (x+(q:R)^a*y)^q = x^q + (q:R)^(a+1)*(x^(q-1)*y+q*z) := by
  obtain ⟨c,hc⟩ := (pow_dvd_pow (q:R) ha).trans (dvd_mul_right _ y)
  rw [pow_one] at hc
  obtain ⟨t,ht⟩ := odd_sq_dvd_geom_sum₂_sub x c hq
  have e := geom_sum₂_mul (x+q*c) x q
  rw [add_sub_cancel_left,←hc] at e
  rw [←hc] at ht
  refine ⟨t*y,?_⟩
  rw [pow_succ]
  linear_combination (q:R)^a*y*ht - e

theorem Shape.power (sh : Shape q n P Q) (g : Fits (2*q) 0 G) (s : Root q G S a) (j : ℕ) :
    ∃ A B : R[X], Shape q (n*j) A B ∧ (q:R[X])^a ∣ (P+S*Q)^j - (A+S*B) := by
  induction j with
  | zero =>
    refine ⟨1,0,⟨by simpa using fits_const (1:R),fits_zero _ _⟩,by simp⟩
  | succ j ih =>
    obtain ⟨A,B,h,δ,e⟩ := ih
    obtain ⟨z,hz⟩ := s.square
    rw [Nat.mul_succ]
    refine ⟨_,_,h.mul sh g,δ*(P+S*Q)+z*B*Q,?_⟩
    rw [pow_succ]
    linear_combination (P+S*Q)*e+B*Q*hz

abbrev red (π : R →+* K) := mapRingHom π

/-- Record the normalized error as v/X^(q−2) modulo q. -/
def Marked (π : R →+* K) (q : ℕ) (G D : R[X]) (n a : ℕ) (v : K[X]) : Prop :=
  ∀ S : R[X], Root q G S (a+1) →
    ∃ P Q V E : R[X], Shape q n P Q ∧ (q:R[X]) ∣ V-1 ∧
      D*V = P+S*Q + (q:R[X])^a*E ∧ X^(q-2)*red π E = red π D*v

variable {π : R →+* K}

theorem Marked.exact (h : Shape q n P Q) (e : Q=0) :
    Marked π q G P n a 0 := by
  subst Q
  intro S _
  exact ⟨P,0,1,0,h,by simp,by simp,by simp⟩

variable (hπ : (q:K) = 0)
include hπ

theorem red_q : red π (q:R[X]) = 0 := by rw [map_natCast]; simpa using congrArg C hπ

theorem unit_reduction {V : R[X]} (h : (q:R[X]) ∣ V-1) : red π V = 1 := by
  obtain ⟨t,ht⟩ := h
  simpa only [map_sub,map_one,map_mul,red_q hπ,zero_mul,sub_eq_zero] using congrArg (red π) ht

theorem Marked.mul (p : Marked π q G D n a v) (p' : Marked π q G D' m a w)
    (g : Fits (2*q) 0 G) (ha : 1 ≤ a) : Marked π q G (D*D') (n+m) a (v+w) := by
  intro S hs
  obtain ⟨P,Q,V,E,f,hV,e,mark⟩ := p S hs
  obtain ⟨A,B,U,F,l,hU,r,mark'⟩ := p' S hs
  obtain ⟨z,hz⟩ := hs.square
  let err := E*(D'*U) + F*(D*V) - (q:R[X])^a*(E*F) + q*z*(Q*B)
  refine ⟨_,_,V*U,err,f.mul l g,unit_mul hV hU,?_,?_⟩
  · rw [mul_mul_mul_comm D, e, r]
    simp only [err,e,r]
    rw [pow_succ] at hz
    linear_combination Q*B*hz
  · have za : red π ((q:R[X])^a) = 0 := by rw [map_pow,red_q hπ,zero_pow (by omega)]
    simp only [err,map_add,map_sub,map_mul,za,red_q hπ,unit_reduction hπ hV,unit_reduction hπ hU,
      zero_mul,sub_zero,add_zero,mul_one]
    linear_combination red π D' * mark + red π D * mark'

theorem Marked.raise (hq : Odd q) (p : Marked π q G D n a v)
    (g : Fits (2*q) 0 G) (ha : 1 ≤ a) :
    Marked π q G (D^q) (n*q) (a+1) v := by
  intro S hs
  obtain ⟨P,Q,V,E,f,hV,e,mark⟩ := p S (hs.reduce _ (by omega))
  obtain ⟨A,B,sh,z,hz⟩ := f.power g hs q
  obtain ⟨t,ht⟩ := odd_step hq (P+S*Q) E ha
  have er : red π (P+S*Q) = red π D := by
    have h := congrArg (red π) e
    simpa only [map_add,map_mul,unit_reduction hπ hV,mul_one,map_pow,red_q hπ,
      zero_pow (show a≠0 by omega),zero_mul,add_zero] using h.symm
  refine ⟨A,B,V^q,(P+S*Q)^(q-1)*E+q*t+q*z,sh,unit_pow hV _,?_,?_⟩
  · rw [← mul_pow,e,ht]
    rw [pow_succ _ (a+1)] at hz
    linear_combination hz
  · simp only [map_add,map_mul,red_q hπ,zero_mul,add_zero,map_pow,er]
    have he : red π D ^ q = red π D ^ (q-1) * red π D := by
      rw [← pow_succ,Nat.sub_add_cancel hq.pos]
    rw [he]
    linear_combination red π D^(q-1) * mark

theorem Marked.iterate (hq : Odd q) (p : Marked π q G D n a v)
    (g : Fits (2*q) 0 G) (ha : 1 ≤ a) (m : ℕ) :
    Marked π q G (D^(q^m : ℕ)) (n*q^m) (a+m) v := by
  induction m with
  | zero => simpa using p
  | succ m ih =>
    rw [pow_succ q m,pow_mul,← Nat.mul_assoc,Nat.add_succ]
    exact ih.raise hπ hq g (by omega)

#print axioms odd_step
#print axioms Marked.mul
#print axioms Marked.iterate
end
end Proofs.Beal.VariableCusp
