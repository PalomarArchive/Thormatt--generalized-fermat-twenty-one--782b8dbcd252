module

public import Proofs.Beal.VariableRealFactor
import Mathlib.Tactic

/-! # Real roots for all three rational branches

The diagonal scalar test already implies that p−1 is invertible modulo q.
With k its least inverse, use p^(2k) for the unramified branch. This
choice simultaneously makes the exponent even and normalizes the power
of the real conductor parameter modulo q.
-/

@[expose] public section
namespace Proofs.Beal.VariableRealUnit
open NumberField VariableRealFactor VariableQuotient VariableSlope

noncomputable section
set_option maxHeartbeats 800000

/-- Detection of unit classes from a rational residue times a q-th power. -/
def UnitDetection (q : ℕ) (K : Type*) [Field K] : Prop :=
  ∀ (ε : (O K)ˣ) (w : O K) (r : ℤ), ¬ (q : ℤ) ∣ r →
    (q : O K)^2 ∣ (ε : O K) * w^q - (r : O K) → ∃ u : (O K)ˣ, ε = u^q

/-- Half the exponent of p in the unramified diagonal equation. -/
def scale (p q : ℕ) : ℕ := (((p-1 : ℕ) : ZMod q)⁻¹).val

variable {p q : ℕ} [hq : Fact q.Prime]

theorem conductor_coprime (hl : 2 < q) (ht : ScalarTests p q) :
    q.Coprime (p-1) := by
  apply hq.out.coprime_iff_not_dvd.mpr
  rintro ⟨m,hm⟩
  have h₂ : Nat.Coprime 2 q :=
    (hq.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hl)).symm
  have hu := congrArg Units.val (ZMod.pow_totient (ZMod.unitOfCoprime 2 (h₂.pow_right 2)))
  rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_two, Units.val_one,
    Nat.totient_prime_pow hq.out (by decide), show 2-1=1 by decide, pow_one] at hu
  apply ht.diagonal
  rw [hm, ← pow_mul, Nat.mul_right_comm, pow_mul, hu, one_pow]

theorem scale_spec (hl : 2 < q) (ht : ScalarTests p q) :
    scale p q < q ∧ ∃ m : ℕ, (p-1)*scale p q = 1+q*m := by
  have h : ((p-1 : ℕ) : ZMod q) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact hq.out.coprime_iff_not_dvd.mp (conductor_coprime hl ht)
  have he : ((1 : ℕ) : ZMod q) = (((p-1)*scale p q : ℕ) : ZMod q) := by
    rw [Nat.cast_one,Nat.cast_mul,scale,ZMod.natCast_zmod_val,mul_inv_cancel₀ h]
  have hp : 1 ≤ (p-1)*scale p q := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,Nat.cast_zero,Nat.cast_one] at he
    exact one_ne_zero he
  obtain ⟨m,hm⟩ := (Nat.modEq_iff_dvd' hp).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)
  exact ⟨ZMod.val_lt _,m,by omega⟩

variable {K : Type*} [Field K]

omit hq in
private theorem extract_root (detect : UnitDetection q K)
    {ε : (O K)ˣ} {w : O K} {r : ℤ}
    (hr : ¬ (q : ℤ) ∣ r) (h : (q : O K)^2 ∣ (ε : O K) * w^q - (r : O K)) :
    ∃ y : O K, (ε : O K) * w^q = y^q := by
  obtain ⟨u,rfl⟩ := detect ε w r hr h
  exact ⟨u*w,by rw [mul_pow,Units.val_pow_eq_pow_val]⟩

variable [NumberField K] [IsCMField K] [hp : Fact p.Prime] {z : K} (hz : IsPrimitiveRoot z p)
include hz

theorem axis_root (hpo : Odd p) (classes : NormClasses q K) (detect : UnitDetection q K)
    {a b c : ℤ} (hab : IsCoprime a b) (he : a^p+b^p = c^q)
    (hs : ¬ (p : ℤ) ∣ a+b) (ha : (q : ℤ)^2 ∣ a*b) :
    ∃ y : O K, quadratic hz a b = y^q := by
  have hcop : IsCoprime (a+b) (a*b) := IsCoprime.mul_right
    (by simpa using hab.symm.mul_add_left_left 1) (by simpa using hab.add_mul_left_left 1)
  have hq' : ¬ (q : ℤ) ∣ (a+b)^2 := by
    have prime := Nat.prime_iff_prime_int.mp hq.out
    intro h
    exact prime.not_isUnit (hcop.isUnit_of_dvd' (prime.dvd_of_dvd_pow h)
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans ha))
  obtain ⟨ε,w,hQ⟩ := unit_representation hz hpo classes hab he (e:=0) (.inl rfl) (by simp [hs])
  rw [pow_zero,one_mul] at hQ
  rw [hQ]
  apply extract_root detect hq'
  rw [← hQ,quadratic,Int.cast_pow,Int.cast_add,sub_right_comm,sub_self,zero_sub]
  have ha' := map_dvd (Int.castRingHom (O K)) ha
  simp only [Int.coe_castRingHom,Int.cast_pow,Int.cast_mul,Int.cast_natCast] at ha'
  exact dvd_neg.mpr (dvd_mul_of_dvd_right ha' _)

private theorem diagonal_root (cop : q.Coprime p) (detect : UnitDetection q K)
    {a b : ℤ} {ε : (O K)ˣ} {w : O K} (n : ℕ)
    (hd : (q : ℤ)^2 ∣ a+b) (hu : ¬ (q : ℤ) ∣ a*b)
    (hQ : (p : O K)^n * quadratic hz a b = delta hz * ((ε : O K)*w^q)) :
    ∃ y : O K, (p : O K)^n * quadratic hz a b = delta hz * y^q := by
  have hr : ¬ (q : ℤ) ∣ -((p : ℤ)^n*(a*b)) := by
    rw [dvd_neg]
    intro h
    have prime := Nat.prime_iff_prime_int.mp hq.out
    exact prime.not_isUnit (cop.isCoprime.isUnit_of_dvd' dvd_rfl
      (prime.dvd_of_dvd_pow ((prime.dvd_or_dvd h).resolve_right hu)))
  have hcop : IsCoprime ((q : O K)^2) (delta hz) := by
    have h : IsCoprime (q : O K) (p : O K) := by
      simpa using cop.isCoprime.intCast (R := O K)
    exact h.pow.of_isCoprime_of_dvd_right (delta_dvd hz)
  have congr : (q : O K)^2 ∣ (ε : O K)*w^q - ((-((p : ℤ)^n*(a*b))) : ℤ) := by
    apply hcop.dvd_of_dvd_mul_left
    rw [mul_sub,← hQ,quadratic]
    push_cast
    have hd' := map_dvd (Int.castRingHom (O K)) hd
    simp only [Int.coe_castRingHom,Int.cast_add,Int.cast_pow,Int.cast_natCast] at hd'
    convert dvd_mul_of_dvd_right
      (hd'.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) ((p:O K)^n) using 1
    ring
  obtain ⟨y,hy⟩ := extract_root detect hr congr
  exact ⟨y,by rw [hQ,hy]⟩

theorem unramified_root (hpo : Odd p) (cop : q.Coprime p)
    (classes : NormClasses q K) (detect : UnitDetection q K)
    {k m : ℕ} (hk : (p-1)*k = 1+q*m)
    {a b c : ℤ} (hab : IsCoprime a b) (he : a^p+b^p = c^q)
    (hs : ¬ (p : ℤ) ∣ a+b) (hd : (q : ℤ)^2 ∣ a+b) (hu : ¬ (q : ℤ) ∣ a*b) :
    ∃ y : O K, (p : O K)^(2*k) * quadratic hz a b = delta hz * y^q := by
  obtain ⟨ε,w,hQ⟩ := unit_representation hz hpo classes hab he (e:=0) (.inl rfl) (by simp [hs])
  rw [pow_zero,one_mul] at hQ
  obtain ⟨v,hv⟩ := ramification_scale hz
  apply diagonal_root hz cop detect (ε := v^k*ε) (w := (delta hz)^m*w) (2*k) hd hu
  rw [hQ,pow_mul,← hv,mul_pow,← pow_mul,hk,pow_add,pow_one,
    Units.val_mul,Units.val_pow_eq_pow_val,mul_pow ((delta hz)^m),← pow_mul,Nat.mul_comm m q]
  ring

theorem ramified_root (hpo : Odd p) (cop : q.Coprime p)
    (classes : NormClasses q K) (detect : UnitDetection q K)
    {a b c : ℤ} (hab : IsCoprime a b) (he : a^p+b^p = c^q)
    (hs : (p : ℤ) ∣ a+b) (hd : (q : ℤ)^2 ∣ a+b) (hu : ¬ (q : ℤ) ∣ a*b) :
    ∃ y : O K, quadratic hz a b = delta hz * y^q := by
  obtain ⟨ε,w,hQ⟩ := unit_representation hz hpo classes hab he (e:=1) (.inr rfl) (by simp [hs])
  simpa only [pow_zero,one_mul] using
    diagonal_root hz cop detect (ε:=ε) (w:=w) 0 hd hu (by simpa using hQ)

/-- The rational and quadratic roots together with their branch data.
The two diagonal alternatives differ by the conductor scale. -/
def RealBranches (q : ℕ) (a b : ℤ) : Prop :=
  IsCoprime a b ∧ ∃ (u : ℤ) (y : O K), u ≠ 0 ∧ y ≠ 0 ∧
    ((¬ (p : ℤ) ∣ a+b) ∧ (q : ℤ)^2 ∣ a*b ∧ ¬ (q : ℤ) ∣ u ∧
       a+b = u^q ∧ quadratic hz a b = y^q ∨
     (¬ (p : ℤ) ∣ a+b) ∧ (q : ℤ)^2 ∣ a+b ∧ (q : ℤ) ∣ u ∧ ¬ (q : ℤ) ∣ a*b ∧
       a+b = u^q ∧ (p : O K)^(2*scale p q)*quadratic hz a b = delta hz*y^q ∨
     (p : ℤ) ∣ a+b ∧ (q : ℤ)^2 ∣ a+b ∧ (q : ℤ) ∣ u ∧ ¬ (q : ℤ) ∣ a*b ∧
       a+b = (p : ℤ)^(q-1)*u^q ∧ quadratic hz a b = delta hz*y^q)

variable [IsCyclotomicExtension {p} ℚ K]

/-- Three real branches using the separate minus and norm tests. -/
theorem roots (h : q < p) (hl : 2 < q) (ht : ScalarTests p q)
    (minus : NoInvertedClasses q K) (classes : NormClasses q K) (detect : UnitDetection q K)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p = c^q) (hc : c ≠ 0) :
    RealBranches hz q a b := by
  obtain ⟨hab,e,u,cases,hs,ram,hu,branches⟩ := VariableSum.integer_branches h hl ht minus hg he hc
  have hpo := hp.out.odd_of_ne_two (hl.trans h).ne'
  have cop := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  have hQ := quadratic_ne_zero hz hpo he hc
  have q0 := hq.out.ne_zero
  refine ⟨hab,u,?_⟩
  rcases branches with ⟨rfl,ha,hq'⟩ | ⟨hd,hq',hn⟩
  · have hp' : ¬ (p : ℤ) ∣ a+b := fun h => Nat.zero_ne_one (ram.mpr h)
    obtain ⟨y,hy⟩ := axis_root hz hpo classes detect hab he hp' ha
    simp only [mul_zero,pow_zero,one_mul] at hs
    exact ⟨y,hu,fun h => hQ (by rw [hy,h,zero_pow q0]),.inl ⟨hp',ha,hq',hs,hy⟩⟩
  rcases cases with rfl | rfl
  · have hp' : ¬ (p : ℤ) ∣ a+b := fun h => Nat.zero_ne_one (ram.mpr h)
    obtain ⟨m,hm⟩ := (scale_spec hl ht).2
    obtain ⟨y,hy⟩ := unramified_root hz hpo cop classes detect hm hab he hp' hd hn
    have hne := mul_ne_zero (pow_ne_zero (2*scale p q)
      (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : O K) ≠ 0)) hQ
    simp only [mul_zero,pow_zero,one_mul] at hs
    exact ⟨y,hu,fun h => hne (by rw [hy,h,zero_pow q0,mul_zero]),
      .inr (.inl ⟨hp',hd,hq',hn,hs,hy⟩)⟩
  · have hp' := ram.mp rfl
    obtain ⟨y,hy⟩ := ramified_root hz hpo cop classes detect hab he hp' hd hn
    rw [mul_one] at hs
    exact ⟨y,hu,fun h => hQ (by rw [hy,h,zero_pow q0,mul_zero]),
      .inr (.inr ⟨hp',hd,hq',hn,hs,hy⟩)⟩

omit [IsCMField K] in
/-- The single full class-number condition implies both class tests. -/
theorem roots_of_classNumber (h : q < p) (hl : 2 < q) (ht : ScalarTests p q)
    (classes : ¬ q ∣ classNumber K) (detect : UnitDetection q K)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p = c^q) (hc : c ≠ 0) :
    RealBranches hz q a b := by
  let : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p,rfl,hl.trans h⟩
  have cop := hq.out.coprime_iff_not_dvd.mpr classes
  exact roots hz h hl ht (NoInvertedClasses.of_coprime cop) (NormClasses.of_full cop)
    detect hg he hc

#print axioms conductor_coprime
#print axioms scale_spec
#print axioms axis_root
#print axioms unramified_root
#print axioms ramified_root
#print axioms roots
#print axioms roots_of_classNumber

end
end Proofs.Beal.VariableRealUnit
