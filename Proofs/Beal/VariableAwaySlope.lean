module

public import Proofs.Beal.VariableAwayFrobenius
public import Proofs.Beal.VariableCrossBuckets
import all Proofs.Beal.VariableSlope
import Mathlib.Tactic

/-! # A finite slope test for both prime orders

Normalize by either invertible coordinate. Every possible slope must
pass both the folded-polynomial test and a homogeneous consequence of
the equation and the sum identity. The latter needs no division by the sum.
-/

@[expose] public section
namespace Proofs.Beal.VariableAwaySlope
open Polynomial VariableSlope
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

/-- The exact input needed by the subsequent integer slope argument. -/
def Sound (p q : ℕ) : Prop :=
  ∀ {a b c u : ℤ} {e : ℕ}, IsCoprime a b → (e=0 ∨ e=1) →
    a^p+b^p=c^q → a+b=(p:ℤ)^((q-1)*e)*u^q →
    cyclotomic p (ZMod (q^2)) ∣ crossDifference q a b → crossDifference q a b = 0

theorem of_lt (hl : 2 < q) (h : q < p) : Sound p q := by
  intro a b c u e hab _ _ _ hd
  apply VariableWrap.crossDifference_zero hl h _ hd
  have hc : IsCoprime (a : ZMod q) (b : ZMod q) := hab.intCast
  simpa only [ne_eq, red_zero, map_intCast] using hc.ne_zero_or_ne_zero

def A (p q e : ℕ) (t : ZMod (q^2)) :=
  ((p : ZMod (q^2))^((q-1)*e))^p * (1+t^p)

def B (p q : ℕ) (t : ZMod (q^2)) := (1+t)^p

def admissible (p q e : ℕ) (t : ZMod (q^2)) : Prop :=
  A p q e t ^ q * B p q t = B p q t ^ q * A p q e t

instance (p q e : ℕ) (t : ZMod (q^2)) : Decidable (admissible p q e t) := by
  unfold admissible
  infer_instance

def Normalized (p q : ℕ) : Prop :=
  ∀ t : ZMod (q^2), cyclotomic p (ZMod (q^2)) ∣ crossDifference q 1 t →
    (admissible p q 0 t ∨ admissible p q 1 t) → t = 0 ∨ t = 1 ∨ 1+t=0

private theorem stable (x : ZMod (q^2)) : (x^q)^q = x^q := by
  apply pow_eq
  rw [map_pow, ZMod.pow_card]

omit hp in
private theorem sum_test {x t z v : ZMod (q^2)} {e : ℕ}
    (hx : IsUnit x) (heq : x^p + (x*t)^p = z^q)
    (hs : x+x*t=(p:ZMod (q^2))^((q-1)*e)*v^q) : admissible p q e t := by
  let U := ((p:ZMod (q^2))^((q-1)*e))^p
  have ha : x^p*A p q e t = U*z^q := by
    rw [← heq, mul_pow]
    unfold U A
    ring
  have hb : x^p*B p q t = U*(v^p)^q := by
    unfold B
    rw [← mul_pow,mul_add,mul_one,hs,mul_pow,← pow_mul v,Nat.mul_comm q p,pow_mul v p q]
  have hh : (x^p*A p q e t)^q*(x^p*B p q t) = (x^p*B p q t)^q*(x^p*A p q e t) := by
    rw [ha,hb,mul_pow,mul_pow U,stable,stable]
    ring
  apply (((hx.pow p).pow q).mul (hx.pow p)).mul_right_inj.mp
  simp only [mul_pow] at hh
  convert hh using 1 <;> ring

omit hq in
private theorem scale (x t : ZMod (q^2)) :
    crossDifference q x (x*t) = C x ^ (q+1) * crossDifference q 1 t := by
  simp only [crossDifference, map_mul, map_one, one_mul]
  rw [show C x+C x*C t*X = C x*(1+C t*X) by ring,
      show C x*C t+C x*X = C x*(C t+X) by ring,
      mul_pow,mul_pow (C x),pow_succ (C x) q]
  ring

omit hp in
private theorem normalized_zero (ok : Normalized p q) (ho : Odd q)
    {x y z v : ZMod (q^2)} {e : ℕ} (hx : IsUnit x) (he : e=0 ∨ e=1)
    (eq : x^p+y^p=z^q) (hs : x+y=(p:ZMod (q^2))^((q-1)*e)*v^q)
    (hd : cyclotomic p (ZMod (q^2)) ∣ crossDifference q x y) :
    crossDifference q x y = 0 := by
  obtain ⟨t,rfl⟩ := (hx.dvd : x ∣ y)
  rw [scale] at hd ⊢
  have d := ((hx.map (C : ZMod (q^2) →+* (ZMod (q^2))[X])).pow (q+1)).dvd_mul_left.mp hd
  have valid := sum_test hx eq hs
  have ht := ok t d (by rcases he with rfl|rfl; exact .inl valid; exact .inr valid)
  suffices crossDifference q 1 t = 0 by rw [this,mul_zero]
  rcases ht with rfl|rfl|hn
  · simp [crossDifference]
  · simp [crossDifference]
  · rw [eq_neg_of_add_eq_zero_right hn,crossDifference,map_neg,map_one,one_mul,one_mul,
      show (-1 : (ZMod (q^2))[X])+X = -(1 + -1 * X) by ring,
      show (-1 : (ZMod (q^2))[X])+X^q = -(1 + -1 * X^q) by ring,ho.neg_pow]
    ring

omit hp in
theorem sound (ok : Normalized p q) (ho : Odd q) : Sound p q := by
  intro a b c u e hab he eq hs hd
  have cp : IsCoprime (a : ZMod q) (b : ZMod q) := hab.intCast
  have eq' := congrArg (fun t : ℤ => (t : ZMod (q^2))) eq
  have hs' := congrArg (fun t : ℤ => (t : ZMod (q^2))) hs
  simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at eq' hs'
  rcases cp.ne_zero_or_ne_zero with ha|hb
  · exact normalized_zero ok ho (unit (by rwa [map_intCast])) he eq' hs' hd
  · have swap : crossDifference q b a = -crossDifference q a b := by
      unfold crossDifference
      rw [neg_sub]
    rw [← neg_eq_zero,← swap]
    rw [← dvd_neg,← swap] at hd
    rw [add_comm] at eq' hs'
    exact normalized_zero ok ho (unit (by rwa [map_intCast])) he eq' hs' hd

open VariableCrossBuckets

/-- Test selected folded coefficients and the two possible sum scales.
The list need not contain every coefficient. -/
def test (p q : ℕ) (indices : List ℕ) (t : ZMod (q^2)) : Bool :=
  decide (t = 0 ∨ t = 1 ∨ 1+t=0) ||
    indices.any (fun i => decide (bucket p q t i ≠ 0)) ||
    decide (¬ (admissible p q 0 t ∨ admissible p q 1 t))

def check (p q : ℕ) (indices : List ℕ) : Bool :=
  (List.range (q^2)).all (fun t => test p q indices (t : ZMod (q^2)))

theorem of_check (h : q ≠ p) (ho : Odd q) {indices : List ℕ}
    (cert : check p q indices) : Sound p q := by
  refine sound ?_ ho
  intro t hd valid
  have ht := List.all_eq_true.mp cert t.val (List.mem_range.mpr t.val_lt)
  simp only [ZMod.natCast_zmod_val,test,Bool.or_eq_true,decide_eq_true_eq,
    List.any_eq_true] at ht
  rcases ht with (ht|⟨i,_,hi⟩)|no
  · exact ht
  · exact (hi (bucket_zero h hd i)).elim
  · exact (no valid).elim

#print axioms of_lt
#print axioms of_check
#print axioms sound
end
end Proofs.Beal.VariableAwaySlope
