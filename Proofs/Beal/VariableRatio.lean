module

public import Proofs.Beal.VariableBinomial
public import Proofs.Beal.VariableRoot
import Mathlib.Tactic

/-! # First digit of the signed ratio

Suppose A = (1-u)^q, B = (1+u)^q and S²-v² = A B.
There is one common correction c with S-v = A c and B = (S+v)c.
Then A-B+2v = (1-c)(A+S+v). The last factor reduces to 2.
This computes the digit without expanding the square root.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp
open Polynomial
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

variable {R K : Type*} [CommRing R] [Field K] {π : R →+* K}
variable {q g n m r : ℕ}
open VariableCharacter

variable [IsDomain R] [CharZero R] [Fact q.Prime] [CharP K q]

theorem ratio_digit (hg : 2*g+1=q)
    (ker : ∀ r, π r=0 ↔ (q:R) ∣ r)
    (u S v E : R) (hu : IsUnit (1-u)) (hs : π S=1)
    (hv : v=u^q*(1+q*E)) (curve : S^2-v^2=(1-u^2)^q) :
    ∃ w : R, S-v=(1-u)^q*(1+q*w) ∧ (1+u)^q=(S+v)*(1+q*w) ∧
      -2*π w = signedDigit q (π E) (π u) := by
  have hq := CharP.cast_eq_zero K q
  have nq : (q:R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  let A := (1-u)^q
  let B := (1+u)^q
  have a : IsUnit A := hu.pow _
  have ra : π A = 1-(π u)^q := by simp only [A,map_pow,map_sub,map_one,sub_pow_char,one_pow]
  have rv : π v = (π u)^q := by rw [hv,map_mul,map_add,map_mul,map_natCast,hq,zero_mul,
    add_zero,map_one,mul_one,map_pow]
  have d : (q:R) ∣ S-v-A := (ker _).mp (by rw [map_sub,map_sub,hs,rv,ra,sub_self])
  obtain ⟨y,hy⟩ := d
  obtain ⟨w,hw⟩ := (a.dvd : A ∣ y)
  have ca : S-v=A*(1+q*w) := by rw [hw] at hy; linear_combination hy
  have cb : B=(S+v)*(1+q*w) := by
    apply mul_left_cancel₀ a.ne_zero
    calc
      A*B = (1-u^2)^q := by rw [show A*B=((1-u)*(1+u))^q by rw [mul_pow]]; congr 1; ring
      _ = (S-v)*(S+v) := by rw [←curve]; ring
      _ = _ := by rw [ca]; ring
  obtain ⟨b,hb,rb⟩ := odd_binomial hg ker u
  change A-B+2*u^q = (q:R)*b at hb
  have digit : b+2*E*u^q = -w*(A+S+v) := by
    apply mul_left_cancel₀ nq
    linear_combination -hb-ca-cb-2*hv
  have dh := congrArg π digit
  simp only [map_add,map_mul,map_pow,map_ofNat,map_neg,ra,hs,rv,rb] at dh
  refine ⟨w,ca,cb,?_⟩
  unfold signedDigit
  linear_combination -dh

#print axioms ratio_digit
end
end Proofs.Beal.VariableCusp
