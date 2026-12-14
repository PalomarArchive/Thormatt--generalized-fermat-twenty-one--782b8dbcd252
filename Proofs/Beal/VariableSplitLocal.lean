module

public import Proofs.Beal.VariableSplitDivision
public import Proofs.Beal.VariableSplitSamples
public import Proofs.Beal.VariableSplitSigned
import Mathlib.Tactic

/-! # Local division on a disk with two rational branch points

All disk parameters, the branch ordinate and its first digit live in
one complete ring. Only the tangent and its test are specified over the
initial residue field. At safe samples the abscissa is nonzero, so the
ordinary signed ratio computes the digit. The endpoints need no such
restriction.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitLocal
open Polynomial VariableCusp VariableCover VariableCharacter VariableSplitSamples
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

variable {R L : Type*} [CommRing R] [Field L] {π : R →+* L}
variable {q g m : ℕ} {x d : R}

structure Disk (q : ℕ) (π : R →+* L) (x d : R) where
  onto : Function.Surjective π
  kernel : ∀ r, π r=0 ↔ (q:R) ∣ r
  γ : R
  β : R
  E : R
  nonzero : π γ ≠ 0
  origin : x = -γ^2
  square : d = β^2
  digit : β = γ^q*(1+q*E)

namespace Disk
variable (D : Disk q π x d) {k : Type*} [Field k] {ι : R →+* k}

theorem beta_square (ι : R →+* k) : (ι D.β)^2 = ι d := by
  simp only [D.square,map_pow]

theorem residue : π x = -(π D.γ)^2 := by
  simp only [D.origin,map_neg,map_pow]

theorem pointX_ne (hι : Function.Injective ι) {t : R} (ht : t ≠ 0)
    (safe : Safe (π D.γ * π t)) : pointX ι x t ≠ 0 := by
  have nt := (map_ne_zero_iff ι hι).mpr ht
  have e : pointX ι x t * (ι t)^2 = ι (1 - (D.γ * t)^2) := by
    simp only [pointX,add_mul,div_mul_cancel₀ _ (pow_ne_zero _ nt),D.origin,
      map_neg,map_pow,map_sub,map_one,map_pow,map_mul,mul_pow]
    ring
  intro h
  rw [h,zero_mul,←map_zero ι] at e
  have bad := congrArg π (hι e)
  rw [map_zero,map_sub,map_one,map_pow,map_mul] at bad
  exact (sq_eq_one_iff.mp (sub_eq_zero.mp bad.symm).symm).elim safe.1 safe.2

variable [CharP L q]

theorem beta_ne (hι : Function.Injective ι) : ι D.β ≠ 0 := by
  apply (map_ne_zero_iff ι hι).mpr
  intro h
  have bad := congrArg π h
  rw [D.digit,map_mul,map_pow,map_add,map_one,map_mul,map_natCast,
    CharP.cast_eq_zero L q,zero_mul,add_zero,mul_one,map_zero] at bad
  exact pow_ne_zero q D.nonzero bad

include D in
theorem origin_dvd (odd : Odd q) : (q:R) ∣ x^q+d := by
  apply (D.kernel _).mp
  rw [map_add,map_pow,D.residue,odd.neg_pow]
  simp only [D.square,D.digit,map_pow,map_mul,map_add,map_one,map_natCast,CharP.cast_eq_zero L q,zero_mul,
    add_zero,mul_one,← pow_mul]
  rw [Nat.mul_comm q]
  ring

variable [Fact q.Prime] [CharZero k] [IsDomain R] [CharZero R]
    [IsAdicComplete (Ideal.span {(q:R)}) R] [IsDedekindDomain (Cover q (ι d))]
    {S : R → R}

variable [Fact (Odd q)]

theorem signed_digit (hg : 2*g+1=q) (hι : Function.Injective ι)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t)
    (hr : ∀ t, (q:R) ∣ S t - 1) (t : R) (safe : Safe (π D.γ * π t)) :
    Reads q π ι (VariableSplitSigned.signedCharacter q (D.beta_square ι) (D.beta_ne hι)
      (pointClass hι hs t)) (signedDigit q (π D.E) (π D.γ * π t)) := by
  by_cases ht : t=0
  · subst t
    rw [pointClass_zero,map_one]
    have h0 : signedDigit q (π D.E) (π D.γ * π 0) = 0 := by
      simp [signedDigit,zero_pow (Fact.out : q.Prime).ne_zero]
    rw [h0]
    exact Reads.one
  rw [pointClass_of_ne hι hs ht]
  obtain ⟨z,hz,cz⟩ := VariableSplitSigned.signed_point (D.beta_square ι)
    (D.beta_ne hι) _ _ (point_curve hι hs ht) (D.pointX_ne hι ht safe)
  rw [cz]
  let u := D.γ * t
  let v := D.β * t^q
  have hu : π u = π D.γ * π t := map_mul π _ _
  have sv : π (S t) = 1 := by
    rw [← map_one π,← sub_eq_zero,← map_sub]
    exact (D.kernel _).mpr (hr t)
  have hv : v = u^q*(1+q*D.E) := by unfold v u; rw [D.digit,mul_pow]; ring
  have cv : (S t)^2-v^2=(1-u^2)^q := by
    rw [hs,radicand,eval_add,eval_pow,eval_add,eval_one,eval_mul,eval_C,eval_pow,
      eval_X,eval_mul,eval_C,eval_pow,eval_X]
    simp only [D.origin,D.square,u,v,mul_pow,← pow_mul]
    rw [Nat.mul_comm 2 q]
    ring
  have he : (z:k)=ι (S t-v)/ι (S t+v) := by
    have nt : (ι t)^q ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff ι hι).mpr ht)
    rw [hz,pointY]
    unfold v
    rw [map_sub,map_add,map_mul,map_pow,div_sub' nt,div_add' _ _ _ nt,
      div_div_div_cancel_right₀ nt]
    rw [mul_comm _ (ι D.β)]
  rw [←hu] at safe ⊢
  exact Reads.ratio hg D.onto D.kernel safe.1 safe.2 sv hv cv z he

variable {K : Type*} [Field K] [Finite L] {incl : K →+* L} {γ E a : K}
    {v : ℕ → K} {t t₀ r : R}

/-- Exact division, with a test in the original field K excluding the
full line in L spanned by the signed branch digit. -/
theorem division (hg : 2*g+1=q) (hgpos : 0<g) (hι : Function.Injective ι)
    (hs : ∀ y, (S y)^2 = (radicand q x d).eval y)
    (hr : ∀ y, (q:R) ∣ S y - 1)
    (hm : 1 ≤ m) (diff : t-t₀=(q:R)^m*r)
    (solves : Solves q incl) (hγ : π D.γ = incl γ) (hE : π D.E = incl E)
    (ha : a^(q-1)=1) (mom : ∀ j < g, π r * π t₀^(2*j) = incl (a * v j)) :
    ∃ (U : ClassGroup (Cover q (ι d))) (b : L),
      pointClass hι hs t / pointClass hι hs t₀ = U^(q^m:ℕ) ∧
      Reads q π ι (VariableSplitSigned.signedCharacter q (D.beta_square ι) (D.beta_ne hι) U) b ∧
      (Test q γ E v → ∀ c : L, c^q=c → b ≠ 2 * shift q (incl E) * c) := by
  classical
  let : Fintype L := Fintype.ofFinite _
  have nz : γ ≠ 0 := (map_ne_zero incl).mp (hγ ▸ D.nonzero)
  have origin : π x = -(incl γ)^2 := by rw [D.residue,hγ]
  obtain ⟨s,w,b,ss,sm,inj,sb,test⟩ := solves.prepare hg D.onto nz origin v ha
  obtain ⟨U,e,digit⟩ := VariableSplitDivision.division hg hgpos D.onto D.kernel
    (D.origin_dvd ⟨g,hg.symm⟩) hι hs hr s w b inj hm diff
    (fun j hj => (sm j hj).trans (mom j hj).symm)
    (VariableSplitSigned.signedCharacter q (D.beta_square ι) (D.beta_ne hι))
    (fun z => Safe (incl γ*z))
    (fun z => signedDigit q (incl E) (incl γ*z)) ss sb (by
      intro y safe
      rw [←hγ] at safe
      rw [←hγ,←hE]
      exact D.signed_digit hg hι hs hr y safe)
  exact ⟨U,_,e,digit,test E⟩

#print axioms pointX_ne
#print axioms signed_digit
#print axioms division
end Disk

variable {k : Type*} [Field k] {ι : R →+* k} [CharP L q] [Fact q.Prime]
    {U T : PowerClasses q k} {b E : L}

/-- A digit outside the prime-field line excludes every power of the
branch character, including negative powers. -/
theorem ne_power (hd : Reads q π ι U b) (ht : Reads q π ι T (2*shift q E))
    (out : ∀ c : L, c^q=c → b ≠ 2*shift q E*c)
    (det : ∀ z, Reads q π ι 1 z → z=0) (n : ℤ) : U ≠ T^n := by
  intro he
  have d := hd.div (ht.zpow n)
  rw [he,div_self'] at d
  have eq := sub_eq_zero.mp (det _ d)
  exact out (n:L) (by rw [← frobenius_def, map_intCast])
    (by rw [eq,zsmul_eq_mul,mul_comm])

/-- A nonzero shift detects the branch character itself. -/
theorem ne_one (ht : Reads q π ι T (2*shift q E)) (odd : Odd q) (hs : shift q E ≠ 0)
    (det : ∀ z, Reads q π ι 1 z → z=0) : T ≠ 1 := by
  intro he
  rw [he] at ht
  obtain ⟨n,hn⟩ := odd
  exact mul_ne_zero (residue_two_ne hn.symm) hs (det _ ht)

#print axioms ne_power
#print axioms ne_one
end
end Proofs.Beal.VariableSplitLocal
