module

public import Proofs.Beal.FortyOneCusp
public import Proofs.Beal.FortyOneLimits
import Mathlib.Tactic

/-! # Gaining one digit without changing the three coefficients -/

@[expose] public section
namespace Proofs.Beal.FortyOneCusp
open Polynomial FortyOneWitt
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

variable {G S D P Q : W[X]} {n a m : ℕ} {v : K[X]}

/-- The linear term of the binomial expansion retains its full next digit,
including at the first positive precision. -/
theorem seventh_step {R : Type*} [CommRing R] (x y : R) (ha : 1 ≤ a) :
    ∃ z : R, (x+7^a*y)^7 = x^7 + 7^(a+1)*(x^6*y+7*z) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
  let u := (7:R)^a
  refine ⟨3*x^5*u*y^2 + 35*x^4*u^2*y^3 + 245*x^3*u^3*y^4 +
    1029*x^2*u^4*y^5 + 2401*x*u^5*y^6 + 2401*u^6*y^7,?_⟩
  simp only [u,pow_succ (7:R) a,pow_succ (7:R) (a+1)]
  ring

theorem perturbed (x y : W[X]) (ha : 1 ≤ a) (m : ℕ) :
    ∃ z : W[X], (x+7^a*y)^(7^m : ℕ) = x^(7^m : ℕ) + 7^(a+m)*z ∧
      red x * red z = red (x^(7^m : ℕ)) * red y := by
  induction m with
  | zero => exact ⟨y,by simp⟩
  | succ m ih =>
    obtain ⟨t,ht,e⟩ := ih
    obtain ⟨z,hz⟩ := seventh_step (x^(7^m : ℕ)) t (show 1 ≤ a+m by omega)
    refine ⟨(x^(7^m : ℕ))^6*t+7*z,?_,?_⟩
    · rw [pow_succ 7 m,pow_mul,pow_mul,ht,Nat.add_succ]; exact hz
    · rw [map_add,map_mul (red) 7,red_seven,zero_mul,add_zero,map_mul,map_pow,
        pow_succ 7 m,pow_mul,map_pow red _ 7]
      linear_combination red (x^(7^m : ℕ))^6*e

theorem Shape.power (sh : Shape n P Q) (g : Fits 14 0 G) (s : Root G S a) (j : ℕ) :
    ∃ A B : W[X], Shape (n*j) A B ∧ (7:W[X])^a ∣ (P+S*Q)^j - (A+S*B) := by
  induction j with
  | zero =>
    refine ⟨1,0,⟨by simpa using fits_const (1:W),fits_zero _ _⟩,by simp⟩
  | succ j ih =>
    obtain ⟨A,B,h,δ,e⟩ := ih
    obtain ⟨z,hz⟩ := s.square
    rw [Nat.mul_succ]
    refine ⟨_,_,h.mul sh g,δ*(P+S*Q)+z*B*Q,?_⟩
    rw [pow_succ]
    linear_combination (P+S*Q)*e+B*Q*hz

theorem unit_pow {V : W[X]} (u : (7:W[X]) ∣ V-1) (j : ℕ) :
    (7:W[X]) ∣ V^j-1 := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; exact unit_mul ih u

theorem Marked.raise (p : Marked G D n a v) (g : Fits 14 0 G) (ha : 1 ≤ a) :
    Marked G (D^7) (n*7) (a+1) v := by
  intro S hs
  obtain ⟨P,Q,V,E,f,hV,e,mark⟩ := p S (hs.reduce _ (by omega))
  obtain ⟨A,B,sh,z,hz⟩ := f.power g hs 7
  obtain ⟨t,ht⟩ := seventh_step (P+S*Q) E ha
  have er : red (P+S*Q) = red D := by
    have h := congrArg red e
    simpa only [map_add,map_mul,unit_reduction hV,mul_one,map_pow,red_seven,
      zero_pow (show a≠0 by omega),zero_mul,add_zero] using h.symm
  refine ⟨A,B,V^7,(P+S*Q)^6*E+7*t+7*z,sh,unit_pow hV _,?_,?_⟩
  · rw [← mul_pow,e,ht]
    rw [pow_succ 7 (a+1)] at hz
    linear_combination hz
  · rw [map_add,map_add,map_mul red 7,map_mul red 7,red_seven,zero_mul,zero_mul,add_zero,
      add_zero,map_mul,map_pow,er,map_pow]
    linear_combination red D^6 * mark

theorem Marked.iterate (p : Marked G D n a v) (g : Fits 14 0 G) (ha : 1 ≤ a) (m : ℕ) :
    Marked G (D^(7^m : ℕ)) (n*7^m) (a+m) v := by
  induction m with
  | zero => simpa using p
  | succ m ih =>
    rw [pow_succ 7 m,pow_mul,← Nat.mul_assoc,Nat.add_succ]
    exact ih.raise g (by omega)

theorem Marked.exact {P Q : W[X]} (h : Shape n P Q) (e : Q=0) :
    Marked G P n a 0 := by
  subst Q
  intro S _
  exact ⟨P,0,1,0,h,by simp,by simp,by simp⟩

theorem Marked.unmark (p : Marked G D n a 0) (s : Root G S (a+1)) :
    ∃ P Q V : W[X], Shape n P Q ∧ 7 ∣ V-1 ∧
      (7:W[X])^(a+1) ∣ D*V - (P+S*Q) := by
  obtain ⟨P,Q,V,E,h,hv,eq,mark⟩ := p S s
  have zero : red E = 0 := by
    rw [mul_zero] at mark
    exact (mul_eq_zero.mp mark).resolve_left (pow_ne_zero _ X_ne_zero)
  have dz : (7 : W[X]) ∣ E := (FortyOneLimits.poly_seven_dvd_iff E).mpr zero
  obtain ⟨z,hz⟩ := dz
  exact ⟨P,Q,V,h,hv,z,by rw [eq,hz,pow_succ]; ring⟩

#print axioms seventh_step
#print axioms perturbed
#print axioms Shape.power
#print axioms Marked.raise
#print axioms Marked.iterate
#print axioms Marked.unmark

end
end Proofs.Beal.FortyOneCusp
