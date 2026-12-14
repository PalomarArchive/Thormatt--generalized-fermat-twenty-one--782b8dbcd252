module

public import Proofs.Beal.FortyOneCharacter

/-! # Signed ratios modulo 49

All calculations take place in a ring of characteristic 49 with reduction to a
field of characteristic seven. No lift to characteristic zero is required.
The numerator and denominator for the axis use δ = −(1−z)²/z.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneDigit
open FortyOneCharacter

variable {R K : Type*} [CommRing R] [Field K]

def num (br : Branch) (w : R) : R :=
  match br with
  | .axis => (1-w)^7*(1+w)
  | .unramified => 41^3*(1+w)
  | .ramified => 2^6*41^6*(1+w)

def den (br : Branch) (w : R) : R :=
  match br with
  | .axis => 2*w^4
  | .unramified => 2*(1-w)
  | .ramified => 1-w

def scale (w : R) : R := (1-w)^6*(1+w)^6

def cleared (br : Branch) (w : R) : R :=
  let N := 1+w
  let D := 1-w
  let A := D^12 + 5*N^2*D^10 + 3*N^4*D^8
  let B := 4*N^8*D^4 + 2*N^10*D^2 + 6*N^12
  match br with
  | .axis => A
  | .unramified => A + 5*N^6*D^6 + B
  | .ramified => A + N^6*D^6 + B

variable [CharP R 49]

set_option maxHeartbeats 1600000 in
theorem beta_identity (br : Branch) (w : R) :
    num br (w^7) * (den br w)^7 * scale w =
      den br (w^7) * (num br w)^7 * (scale w + 7 * cleared br w) := by
  cases br <;> simp only [scale, cleared, num, den] <;> grind only

omit [CharP R 49] in
private theorem digit_reduction (π : R →+* K) {w E : R}
    (hw : IsPrimitiveRoot (π w) 41) (br : Branch) (h : E * scale w = cleared br w) :
    π E * ratio (π w) ^ 6 = digitNumerator br (ratio (π w)) := by
  have hd := sub_ne_zero.mpr (hw.ne_one (by decide)).symm
  have he := congrArg π h
  cases br <;>
    simp only [scale, cleared, digitNumerator, ratio, map_mul, map_pow, map_sub,
      map_one, map_add, map_ofNat] at he ⊢ <;> field_simp
  · apply mul_left_cancel₀ (pow_ne_zero 6 hd)
    linear_combination he
  · linear_combination he
  · linear_combination he

theorem beta_digit (π : R →+* K) {w Γ β : R} (hw : IsPrimitiveRoot (π w) 41)
    (br : Branch) (hu : IsUnit (scale w)) (hd : IsUnit (den br (w^7)))
    (hg : IsUnit (den br w))
    (hΓ : Γ * den br w = num br w) (hβ : β * den br (w^7) = num br (w^7)) :
    ∃ E : R, β = Γ^7*(1+7*E) ∧ π E * ratio (π w)^6 = digitNumerator br (ratio (π w)) := by
  obtain ⟨E,hE⟩ := (hu.dvd : scale w ∣ cleared br w)
  rw [mul_comm] at hE
  refine ⟨E, ?_, digit_reduction π hw br hE.symm⟩
  have hb := beta_identity br w
  rw [← hΓ, ← hβ, hE, mul_pow] at hb
  apply (hd.mul ((hg.pow 7).mul hu)).mul_left_cancel
  linear_combination hb

private theorem square_lift {S x E : R}
    (h : S^2 = (1-x^2)^7 + ((1+7*E)*x^7)^2) (h₁ : 7 ∣ S-1) :
    S = 25*(1 + (1-x^2)^7 + ((1+7*E)*x^7)^2) := by
  obtain ⟨k,hk⟩ := h₁
  rw [add_assoc, ← h, sub_eq_iff_eq_add.mp hk]
  grind only

set_option maxHeartbeats 600000 in
theorem signed_identity {S x E : R}
    (h : S^2 = (1-x^2)^7 + ((1+7*E)*x^7)^2) (h₁ : 7 ∣ S-1) :
    (S - (1+7*E)*x^7) * (1+x)^7 =
      (S + (1+7*E)*x^7) * (1-x)^7 * (1-7*signedDigit E x) := by
  rw [square_lift h h₁]
  unfold signedDigit
  grind only

private def HasDigit (u : Rˣ) (d : R) : Prop :=
  ∃ v : Rˣ, (u : R) = (v : R)^7 * (1-7*d)

private theorem unit_identity (d e : R) :
    (1-7*d) * (1-7*e) = 1-7*(d+e) := by grind only

private theorem HasDigit.mul {u v : Rˣ} {d e : R} (h : HasDigit u d) (k : HasDigit v e) :
    HasDigit (u*v) (d+e) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a*b, by rw [Units.val_mul, Units.val_mul, ha, hb, mul_pow, ← unit_identity]; ring⟩

private theorem HasDigit.inv {u : Rˣ} {d : R} (h : HasDigit u d) :
    HasDigit u⁻¹ (-d) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a⁻¹, u.isUnit.mul_left_cancel ?_⟩
  rw [Units.mul_inv, ha, mul_mul_mul_comm, ← mul_pow, Units.mul_inv, unit_identity]
  simp

private theorem HasDigit.pow {u : Rˣ} {d : R} (h : HasDigit u d) (n : ℕ) :
    HasDigit (u^n) ((n:R)*d) := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih => simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using ih.mul h

private theorem HasDigit.zpow {u : Rˣ} {d : R} (h : HasDigit u d) (n : ℤ) :
    HasDigit (u^n) ((n:R)*d) := by
  cases n with
  | ofNat n => simpa using h.pow n
  | negSucc n =>
    rw [zpow_negSucc, show ((Int.negSucc n : ℤ) : R)*d = -(((n+1:ℕ):R)*d) by
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]; ring]
    exact (h.pow (n+1)).inv

variable {ι : Type*}

private theorem prod_digit (t : Finset ι) (u : ι → Rˣ) (d : ι → R)
    (h : ∀ i ∈ t, HasDigit (u i) (d i)) :
    HasDigit (∏ i ∈ t, u i) (∑ i ∈ t, d i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [CharP K 7]

/-- Properties of reduction from the length-two ring of an unramified extension. -/
structure Reduction (π : R →+* K) : Prop where
  ker : ∀ y, π y = 1 → 7 ∣ y-1
  annihilator : ∀ d, 7*d = 0 → π d = 0

private theorem HasDigit.trivial {π : R →+* K} (red : Reduction π) {u : Rˣ} {d : R}
    (h : HasDigit u d) (hp : ∃ y : R, (u:R) = y^7) : π d = 0 := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨y,hy⟩ := hp
  let t := (↑v⁻¹ : R)*y
  have ht : t^7 = 1-7*d := by
    unfold t
    rw [mul_pow, ← hy, hv, ← mul_assoc, ← mul_pow, Units.inv_mul]
    simp
  have hπ : π t = 1 := by
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    apply (frobenius K 7).injective
    rw [map_one, frobenius_def, ← map_pow, ht]
    simp only [map_sub, map_one, map_mul, map_ofNat]
    grind only
  obtain ⟨b,hb⟩ := red.ker _ hπ
  rw [sub_eq_iff_eq_add.mp hb] at ht
  apply red.annihilator
  grind only

omit [CharP K 7] in
private theorem sample {S x E : R} {u : Rˣ}
    (h : S^2 = (1-x^2)^7 + ((1+7*E)*x^7)^2) (h₁ : 7 ∣ S-1)
    (hp : IsUnit (1+x)) (hm : IsUnit (1-x)) (hs : IsUnit (S + (1+7*E)*x^7))
    (hu : (u:R) * (S + (1+7*E)*x^7) = S - (1+7*E)*x^7) :
    HasDigit u (signedDigit E x) := by
  refine ⟨hm.unit*hp.unit⁻¹, ((hp.pow 7).mul hs).mul_left_cancel ?_⟩
  have hc := signed_identity h h₁
  rw [← hu] at hc
  rw [Units.val_mul, IsUnit.unit_spec, mul_pow]
  calc
    _ = (S + (1+7*E)*x^7)*(1-x)^7*(1-7*signedDigit E x) := by rw [← hc]; ring
    _ = _ := by
      have hinv : (1+x)^7 * (↑hp.unit⁻¹ : R)^7 = 1 := by
        rw [← mul_pow, show (1+x)*(↑hp.unit⁻¹ : R) = 1 from hp.unit.mul_inv, one_pow]
      linear_combination -(S + (1+7*E)*x^7)*(1-x)^7*(1-7*signedDigit E x)*hinv

/-- A collection of actual signed ratios giving the required two log coordinates
cannot multiply to a seventh power, even with negative multiplicities. -/
theorem signed_obstruction {π : R →+* K} (red : Reduction π) {w Γ β : R}
    (hw : IsPrimitiveRoot (π w) 41) (br : Branch) (hu : IsUnit (scale w))
    (hd : IsUnit (den br (w^7))) (hg : IsUnit (den br w))
    (hΓ : Γ * den br w = num br w) (hβ : β * den br (w^7) = num br (w^7))
    (t : Finset ι) (weight : ι → ℤ) (T S : ι → R) (u : ι → Rˣ)
    (points : ∀ i ∈ t,
      S i ^ 2 = (1-(Γ*T i)^2)^7 + (β*T i^7)^2 ∧ 7 ∣ S i-1 ∧
      IsUnit (1+Γ*T i) ∧ IsUnit (1-Γ*T i) ∧ IsUnit (S i+β*T i^7) ∧
      (u i:R) * (S i+β*T i^7) = S i-β*T i^7)
    {a : K} (ha : a^6 = 1)
    (hfirst : combine t weight (fun i => π (Γ*T i)) first = a * firstTarget br (ratio (π w)))
    (htotal : combine t weight (fun i => π (Γ*T i)) first +
        combine t weight (fun i => π (Γ*T i)) third +
        combine t weight (fun i => π (Γ*T i)) fifth =
      a * firstTarget br (ratio (π w)) * sumFactor br (ratio (π w))) :
    ¬ ∃ y : R, ((∏ i ∈ t, u i ^ weight i : Rˣ) : R) = y^7 := by
  obtain ⟨E,hE,hπ⟩ := beta_digit π hw br hu hd hg hΓ hβ
  have digit : ∀ i ∈ t, HasDigit (u i ^ weight i) ((weight i : R)*signedDigit E (Γ*T i)) := by
    intro i hi
    have ht := points i hi
    rw [show β*T i^7 = (1+7*E)*(Γ*T i)^7 by rw [hE]; ring] at ht
    obtain ⟨h,h₁,hp,hm,hs,hv⟩ := ht
    exact (sample h h₁ hp hm hs hv).zpow _
  intro hp
  have hz := (prod_digit t _ _ digit).trivial red hp
  apply nonzero_combination t weight (fun i => π (Γ*T i)) hw ha br hπ hfirst htotal
  simpa only [combine, signedDigit, map_sum, map_mul, map_intCast, map_neg, map_add,
    map_pow, map_ofNat] using hz

end Proofs.Beal.FortyOneDigit

#print axioms Proofs.Beal.FortyOneDigit.beta_digit
#print axioms Proofs.Beal.FortyOneDigit.signed_identity
#print axioms Proofs.Beal.FortyOneDigit.signed_obstruction
