module

public import Proofs.Beal.VariableAwaySlope
import all Proofs.Beal.VariableSlope
import all Proofs.Beal.VariableAwaySlope
import Mathlib.Tactic

/-! # The slope with arbitrary integral scales on the two powers

If the sum and the original equation have different coefficients,
normalize both with the same unit coordinate. Testing the homogeneous
relation modulo q² also handles vanishing of either side.
-/

@[expose] public section
namespace Proofs.Beal.VariableThreeSlope
open Polynomial VariableSlope VariableCrossBuckets
noncomputable section
set_option maxHeartbeats 1000000

variable {p q : ℕ} {r d : ℤ} [hp : Fact p.Prime] [hq : Fact q.Prime]

def Sound (p q : ℕ) (r d : ℤ) : Prop :=
  ∀ {a b c u : ℤ}, IsCoprime a b →
    a^p+b^p=r*c^q → a+b=d*u^q →
    cyclotomic p (ZMod (q^2)) ∣ crossDifference q a b →
    (q:ℤ)^2 ∣ a+b ∧ (q:ℤ) ∣ u ∧ ¬ (q:ℤ) ∣ a*b

def A (p q : ℕ) (d : ℤ) (t : ZMod (q^2)) := (d:ZMod (q^2))^p*(1+t^p)
def B (p q : ℕ) (r : ℤ) (t : ZMod (q^2)) := (r:ZMod (q^2))*(1+t)^p

def test (p q : ℕ) (r d : ℤ) (indices : List ℕ) (t : ZMod (q^2)) : Bool :=
  decide (1+t=0) || indices.any (fun i => decide (bucket p q t i ≠ 0)) ||
    decide (A p q d t^q*B p q r t ≠ B p q r t^q*A p q d t)

def check (p q : ℕ) (r d : ℤ) (indices : List ℕ) : Bool :=
  (List.range (q^2)).all (fun t => test p q r d indices (t : ZMod (q^2)))

omit hp in
private theorem homogeneous {x t z v : ZMod (q^2)}
    (hx : IsUnit x) (heq : x^p+(x*t)^p=(r:ZMod (q^2))*z^q)
    (hs : x+x*t=(d:ZMod (q^2))*v^q) :
    A p q d t^q*B p q r t = B p q r t^q*A p q d t := by
  let U := (r:ZMod (q^2))*d^p
  have ha : x^p*A p q d t = U*z^q := by
    unfold U A
    rw [mul_right_comm (r:ZMod (q^2)),←heq,mul_pow]
    ring
  have hb : x^p*B p q r t = U*(v^p)^q := by
    unfold U B
    rw [mul_left_comm,← mul_pow,mul_add,mul_one,hs,mul_pow,← pow_mul v,Nat.mul_comm q p,pow_mul v p q,mul_assoc]
  have hh : (x^p*A p q d t)^q*(x^p*B p q r t) = (x^p*B p q r t)^q*(x^p*A p q d t) := by
    rw [ha,hb,mul_pow,mul_pow U,VariableAwaySlope.stable,VariableAwaySlope.stable]
    ring
  apply (((hx.pow p).pow q).mul (hx.pow p)).mul_right_inj.mp
  simp only [mul_pow] at hh
  convert hh using 1 <;> ring

private theorem normalized (h : q ≠ p) {indices : List ℕ} (cert : check p q r d indices)
    {x y z v : ZMod (q^2)} (hx : IsUnit x) (eq : x^p+y^p=(r:ZMod (q^2))*z^q)
    (hs : x+y=(d:ZMod (q^2))*v^q) (hd : cyclotomic p (ZMod (q^2)) ∣ crossDifference q x y) :
    x+y=0 := by
  obtain ⟨t,rfl⟩ := (hx.dvd : x ∣ y)
  rw [VariableAwaySlope.scale] at hd
  have d := ((hx.map (C : ZMod (q^2) →+* (ZMod (q^2))[X])).pow (q+1)).dvd_mul_left.mp hd
  have ht := List.all_eq_true.mp cert t.val (List.mem_range.mpr t.val_lt)
  simp only [ZMod.natCast_zmod_val,test,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at ht
  rcases ht with (ht|⟨i,_,hi⟩)|no
  · simpa only [mul_add,mul_one,mul_zero,one_mul] using congrArg (x * ·) ht
  · exact (hi (bucket_zero h d i)).elim
  · exact (no (homogeneous hx eq hs)).elim

omit hp in
private theorem finish {a b u : ℤ} (hd : ¬(q:ℤ) ∣ d) (hab : IsCoprime a b)
    (hs : a+b=d*u^q) (z : (a:ZMod (q^2))+b=0) :
    (q:ℤ)^2 ∣ a+b ∧ (q:ℤ) ∣ u ∧ ¬ (q:ℤ) ∣ a*b := by
  have hsum : (q:ℤ)^2 ∣ a+b := by
    rw [←Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add]
    exact z
  have div := (dvd_pow_self (q:ℤ) (by decide : 2 ≠ 0)).trans hsum
  have prime := Nat.prime_iff_prime_int.mp hq.out
  refine ⟨hsum,prime.dvd_of_dvd_pow ((prime.dvd_or_dvd (show (q:ℤ) ∣ d*u^q by rwa [←hs])).resolve_left hd),?_⟩
  intro bad
  rcases prime.dvd_or_dvd bad with ha|hb
  · exact prime.not_isUnit (hab.isUnit_of_dvd' ha ((dvd_add_right ha).mp div))
  · exact prime.not_isUnit (hab.isUnit_of_dvd' ((dvd_add_left hb).mp div) hb)

theorem of_check (h : q ≠ p) (hu : ¬(q:ℤ) ∣ d) {indices : List ℕ} (cert : check p q r d indices) : Sound p q r d := by
  intro a b c u hab eq hs hd
  have cp : IsCoprime (a : ZMod q) (b : ZMod q) := hab.intCast
  have eq' := congrArg (fun t : ℤ => (t : ZMod (q^2))) eq
  have hs' := congrArg (fun t : ℤ => (t : ZMod (q^2))) hs
  simp only [Int.cast_add,Int.cast_mul,Int.cast_pow] at eq' hs'
  apply finish hu hab hs
  rcases cp.ne_zero_or_ne_zero with ha|hb
  · exact normalized h cert (unit (by rwa [map_intCast])) eq' hs' hd
  · have swap : crossDifference q b a = -crossDifference q a b := by
      unfold crossDifference
      rw [neg_sub]
    rw [← dvd_neg,← swap] at hd
    rw [add_comm] at eq' hs' ⊢
    exact normalized h cert (unit (by rwa [map_intCast])) eq' hs' hd

scoped instance : Fact (Nat.Prime 17) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem seventeen {e : ℕ} (he : e=0 ∨ e=1) :
    Sound 17 7 3 (3*17^((7-1)*e)) := by
  rcases he with rfl|rfl <;>
    apply of_check (indices:=[0]) (by decide) (by decide) <;> decide +kernel

#print axioms of_check
#print axioms seventeen
end
end Proofs.Beal.VariableThreeSlope
