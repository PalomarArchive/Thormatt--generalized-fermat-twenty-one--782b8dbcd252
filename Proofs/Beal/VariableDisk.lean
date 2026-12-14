module

public import Proofs.Beal.VariableProbe
public import Proofs.Beal.VariableCuspPrincipal
public import Proofs.Beal.VariableSamples
import Mathlib.Tactic

/-! # The branch character on an integral parameter disk

Two coefficient rings are used. The parameter is defined in the smaller
ring R. Its lift to W permits signed evaluations at the two conjugate
branch ordinates. Only the residue extension has to carry an involution.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp
open Polynomial
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

variable {R K : Type*} [CommRing R] [Field K] {π : R →+* K}
variable {q g n m r : ℕ}
open VariableCover VariableCharacter
variable {W L : Type*} [CommRing W] [Field L] {ρ : W →+* L} {x d : R}

structure Disk (q : ℕ) (π : R →+* K) (ρ : W →+* L) (x d : R) where
  lift : R →+* W
  incl : K →+* L
  compat : ∀ r, ρ (lift r)=incl (π r)
  onto : Function.Surjective π
  kernel : ∀ r, π r=0 ↔ (q:R) ∣ r
  ontoW : Function.Surjective ρ
  kernelW : ∀ r, ρ r=0 ↔ (q:W) ∣ r
  j : L →+* L
  fixed : ∀ a, j (incl a) = incl a
  range : ∀ b, j b=b → ∃ a, incl a=b
  γ : W
  β : W
  E : W
  nonzero : ρ γ ≠ 0
  neg : j (ρ γ) = -ρ γ
  origin : lift x = -γ^2
  square : lift d = β^2
  digit : β = γ^q*(1+q*E)

namespace Disk
variable (D : Disk q π ρ x d)
def normalized (D : Disk q π ρ x d) (t : R) := ρ D.γ * D.incl (π t)
def value (D : Disk q π ρ x d) (t : R) := signedDigit q (ρ D.E) (D.normalized t)

theorem normalized_neg (t : R) : D.j (D.normalized t) = -D.normalized t := by
  rw [normalized,map_mul,D.neg,D.fixed,neg_mul]

theorem value_congr {a b : R} (h : π a=π b) : D.value a=D.value b := by
  simp only [value,normalized,h]

theorem beta_square {k T : Type*} [Field k] [Field T] [Algebra k T]
    {ι : R →+* k} {i : W →+* T}
    (square : ∀ a, algebraMap k T (ι a) = i (D.lift a)) :
    (i D.β)^2=algebraMap k T (ι d) := by
  rw [square,D.square,map_pow]

variable [Fact q.Prime] [CharP L q]

omit [Fact q.Prime] in
include D in
theorem origin_dvd (odd : Odd q) : (q:R) ∣ x^q+d := by
  apply (D.kernel _).mp
  apply D.incl.injective
  rw [← D.compat,map_zero,map_add,map_pow,D.origin,D.square,D.digit,odd.neg_pow]
  simp only [map_add,map_neg,map_pow,map_mul,map_one,map_natCast,CharP.cast_eq_zero L q,zero_mul,
    add_zero,mul_one,← pow_mul]
  rw [Nat.mul_comm q]
  ring

theorem safe (hg : 2*g+1=q) (t : R) : D.normalized t ≠ 1 ∧ D.normalized t ≠ -1 := by
  have two : (2:L) ≠ 0 := by
    rw [← Nat.cast_two,Ne,CharP.cast_eq_zero_iff L]
    intro h
    have := Nat.le_of_dvd (by decide : 0<2) h
    have := (Fact.out : q.Prime).two_le
    omega
  have e := D.normalized_neg t
  constructor
  · intro h
    rw [h,map_one] at e
    exact two (by linear_combination e)
  · intro h
    rw [h,map_neg,map_one,neg_neg] at e
    exact two (by linear_combination -e)

variable {k T : Type*} [Field k] [CharZero k] [Field T] [Algebra k T]
    {ι : R →+* k} {i : W →+* T} {S : R → R}
    [IsDomain W] [CharZero W] [IsAdicComplete (Ideal.span {(q:W)}) W]
    [Fact (Odd q)] [IsDedekindDomain (Cover q (ι d))]
    [Fact (Irreducible (branchPoly (ι d)))]


theorem signed_digit (hg : 2*g+1=q) (hι : Function.Injective ι)
    (square : ∀ a, algebraMap k T (ι a) = i (D.lift a))
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t)
    (hr : ∀ t, (q:R) ∣ S t - 1) (t : R) :
    Reads q ρ i (signedCharacter q (i D.β) (D.beta_square square) (pointClass hι hs t))
      (D.value t) := by
  by_cases ht : t=0
  · subst t
    rw [pointClass_zero,map_one]
    have odd : Odd q := Fact.out
    have h0 : D.value 0=0 := by
      simp [value,normalized,signedDigit,zero_pow odd.pos.ne']
    rw [h0]
    exact Reads.one
  rw [pointClass_of_ne hι hs ht]
  obtain ⟨z,hz,cz⟩ := signed_point (i D.β) (D.beta_square square) _ _ (point_curve hι hs ht)
  rw [cz]
  let u := D.γ * D.lift t
  let v := D.β * D.lift t^q
  have hu : ρ u = D.normalized t := by unfold u; rw [map_mul,D.compat]; rfl
  have sv : ρ (D.lift (S t))=1 := by
    rw [D.compat,sub_eq_zero.mp (show π (S t)-1=0 by
      rw [← map_one π,← map_sub]; exact (D.kernel _).mpr (hr t)),map_one]
  have hv : v = u^q*(1+q*D.E) := by unfold v u; rw [D.digit,mul_pow]; ring
  have cv : (D.lift (S t))^2-v^2=(1-u^2)^q := by
    rw [←map_pow,hs,radicand,eval_add,eval_pow,eval_add,eval_one,eval_mul,eval_C,eval_pow,
      eval_X,eval_mul,eval_C,eval_pow,eval_X]
    simp only [v,u,map_add,map_mul,map_pow,map_one,D.origin,D.square,mul_pow,← pow_mul]
    rw [Nat.mul_comm 2 q]
    ring
  have he : (z:T)=i (D.lift (S t)-v)/i (D.lift (S t)+v) := by
    have ne : algebraMap k T (ι t) ≠ 0 :=
      (_root_.map_ne_zero _).mpr ((map_ne_zero_iff ι hι).mpr ht)
    have nt : (i (D.lift t))^q ≠ 0 := pow_ne_zero _ (by rw [←square]; exact ne)
    rw [hz,pointY,map_div₀,map_pow,square,square]
    unfold v
    rw [map_sub,map_add,map_mul,map_pow,div_sub' nt,div_add' _ _ _ nt,
      div_div_div_cancel_right₀ nt]
    rw [mul_comm _ (i D.β)]
  unfold value
  rw [←hu]
  obtain ⟨a,b⟩ := D.safe hg t
  rw [←hu] at a b
  exact Reads.ratio hg D.ontoW D.kernelW a b sv hv cv z he

#print axioms origin_dvd
#print axioms signed_digit
end Disk
end
end Proofs.Beal.VariableCusp
