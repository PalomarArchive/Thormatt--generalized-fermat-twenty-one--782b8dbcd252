module

public import Proofs.Beal.FortyOneLocalSpan
public import Proofs.Beal.FortyOneDigit

/-! # All three local character tests, including existence of samples

The first, third and fifth targets are the scaled reductions. The chosen
negative-space parameters can be lifted arbitrarily. Only two digits of
the normalized local points are used.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneTargets
open FortyOneCharacter FortyOneLocalSpan FortyOneDigit

variable {K : Type*} [Field K] [CharP K 7]

def higherTarget (m : ℕ) (br : Branch) (r : K) : K :=
  match br with
  | .axis => firstTarget br r * r^m
  | _ => 0

omit [CharP K 7] in
private theorem total (br : Branch) (a r : K) :
    a*firstTarget br r + a*higherTarget 2 br r + a*higherTarget 4 br r =
      a*firstTarget br r * sumFactor br r := by
  cases br <;> simp only [higherTarget, sumFactor] <;> ring

private theorem nonzero {w : K} (hw : IsPrimitiveRoot w 41) :
    w ≠ 0 ∧ 1-w ≠ 0 ∧ 1+w ≠ 0 := by
  have h₂ : w^2 ≠ 1 := mt (hw.pow_eq_one_iff_dvd 2).mp (by decide)
  exact ⟨hw.ne_zero (by decide : 41 ≠ 0), sub_ne_zero.mpr (hw.ne_one (by decide)).symm, by grind⟩

private theorem invert (j : K →+* K) (hj : ∀ z, j z = z^(7^20 : ℕ))
    {w : K} (hw : IsPrimitiveRoot w 41) : j w = w⁻¹ := by
  have hn := (nonzero hw).1
  rw [hj, ← mul_left_inj' hn, inv_mul_cancel₀ hn, ← pow_succ]
  exact (hw.pow_eq_one_iff_dvd _).mpr (by decide)

private theorem ratio_neg (j : K →+* K) (hj : ∀ z, j z = z^(7^20 : ℕ))
    {w : K} (hw : IsPrimitiveRoot w 41) : j (ratio w) = -ratio w := by
  obtain ⟨hn,hd,_⟩ := nonzero hw
  unfold ratio
  rw [map_div₀, map_add, map_sub, map_one, invert j hj hw]
  have hne : 1-w⁻¹ ≠ 0 := sub_ne_zero.mpr (by simpa using (hw.ne_one (by decide)))
  rw [← neg_div, div_eq_div_iff hne hd]
  field_simp
  ring

omit [CharP K 7] in
private theorem first_neg (j : K →+* K) {r : K} (hr : j r = -r) (br : Branch) :
    j (firstTarget br r) = -firstTarget br r := by
  cases br <;> simp [firstTarget, hr, neg_div, map_ofNat]

omit [CharP K 7] in
private theorem higher_neg (j : K →+* K) {r : K} (hr : j r = -r)
    (br : Branch) (n : ℕ) (hn : Even n) :
    j (higherTarget n br r) = -higherTarget n br r := by
  cases br <;> simp [higherTarget, first_neg j hr, hr, hn.neg_pow]

theorem target_weights [Finite K] (j : K →+* K) [Fintype (Negative j)]
    (hj : ∀ z, j z = z^(7^20 : ℕ)) {w a : K} (hw : IsPrimitiveRoot w 41)
    (ha : a^6 = 1) (br : Branch) :
    ∃ weight : Negative j → ℤ,
      combine Finset.univ weight Subtype.val first = a*firstTarget br (ratio w) ∧
      combine Finset.univ weight Subtype.val third = a*higherTarget 2 br (ratio w) ∧
      combine Finset.univ weight Subtype.val fifth = a*higherTarget 4 br (ratio w) := by
  have hf : j a = a := by
    rw [hj]
    have h (n : ℕ) : a^(7^n : ℕ) = a := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_mul, ih, show (7:ℕ) = 6+1 from rfl, pow_succ, ha, one_mul]
    exact h _
  obtain ⟨_,hd,hn⟩ := nonzero hw
  have hr := ratio_neg j hj hw
  apply coordinates j hj hr (div_ne_zero hn hd)
  · rw [map_mul,hf,first_neg j hr,mul_neg]
  · rw [map_mul,hf,higher_neg j hr br _ (by decide : Even 2),mul_neg]
  · rw [map_mul,hf,higher_neg j hr br _ (by decide : Even 4),mul_neg]

end Proofs.Beal.FortyOneTargets

#print axioms Proofs.Beal.FortyOneTargets.target_weights
