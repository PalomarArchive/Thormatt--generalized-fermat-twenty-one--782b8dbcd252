module

public import Proofs.Beal.VariableSlope
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The slope sieve for all odd primes p > q

Modulo X^p − 1 the high coefficients of the cross product fold onto
the low coefficients. The coefficient of degree q − 2 is unaffected
for p ≥ q + 4. For twin primes use the two folded coefficients at
degrees one and two to recover the same congruence of squares.
-/

@[expose] public section
namespace Proofs.Beal.VariableWrap
open Polynomial VariableSlope
noncomputable section
set_option maxHeartbeats 700000

variable {q p : ℕ} {R : Type*} [CommRing R]

private theorem coeff_linear (x y : R) (n i : ℕ) :
    ((C x+C y*X)^n).coeff i = (n.choose i : R) * (x^(n-i)*y^i) := by
  rw [add_comm,add_pow,← lcoeff_apply,map_sum]
  simp only [lcoeff_apply,mul_pow,← C_eq_natCast,← C_pow,coeff_mul_C,coeff_C_mul,coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro j _ ne
    simp [Ne.symm ne]
  · simp only [Finset.mem_range, not_lt]
    intro h
    rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero]

private def low (q i : ℕ) (x y : R) :=
  x^(q-i)*y^i*y - y^(q-i)*x^i*x

private def high (q i : ℕ) (x y : R) :=
  x^(q-i)*y^i*x - y^(q-i)*x^i*y

private theorem low_coeff (x y : ZMod (q^2)) {i : ℕ} (hi : i < q) :
    (crossDifference q x y).coeff i = (q.choose i : ZMod (q^2)) * low q i x y := by
  simp only [crossDifference,mul_add,← mul_assoc,coeff_sub,coeff_add,coeff_mul_C,
    coeff_mul_X_pow',ite_eq_right (not_le.mpr hi),add_zero,coeff_linear,low]
  ring

private theorem high_coeff (x y : ZMod (q^2)) {i : ℕ} (hi : 0 < i) :
    (crossDifference q x y).coeff (i+q) = (q.choose i : ZMod (q^2)) * high q i x y := by
  simp only [crossDifference,mul_add,← mul_assoc,coeff_sub,coeff_add,coeff_mul_C,
    coeff_mul_X_pow,coeff_linear,high,Nat.choose_eq_zero_of_lt (show q < i+q by omega),
    Nat.cast_zero,zero_mul,zero_add]
  ring

private theorem fold [Nontrivial R] {f : R[X]} (hp : 0 < p) (hd : f.natDegree < 2*p)
    (hf : X^p-1 ∣ f) {i : ℕ} (hi : i < p) :
    f.coeff i + f.coeff (i+p) = 0 := by
  obtain ⟨g,rfl⟩ := hf
  by_cases hg : g = 0
  · simp [hg]
  have hn : (X^p-1 : R[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : R) hp.ne'
  have dn : (X^p-1 : R[X]).natDegree = p := by
    simpa only [C_1] using natDegree_X_pow_sub_C (n:=p) (1 : R)
  have hdeg : g.natDegree < p := by
    rw [natDegree_mul' (by rw [hn.leadingCoeff,one_mul]; exact leadingCoeff_ne_zero.mpr hg),dn] at hd
    omega
  rw [sub_mul,one_mul,coeff_sub,coeff_X_pow_mul',ite_eq_right (not_le.mpr hi),coeff_sub,
    coeff_X_pow_mul,coeff_eq_zero_of_natDegree_lt (show g.natDegree < i+p by omega)]
  ring

private theorem redq {x : ZMod (q^2)} [hq : Fact q.Prime] :
    (q : ZMod (q^2))*x = 0 ↔ ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q) x = 0 := by
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
    ZMod.natCast_eq_zero_iff, sq]
  exact mul_dvd_mul_iff_left hq.out.ne_zero

private abbrev red (q : ℕ) : ZMod (q^2) →+* ZMod q :=
  ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q)

private theorem low_map (q i : ℕ) (x y : ZMod (q^2)) :
    red q (low q i x y) = low q i (red q x) (red q y) := by
  simp only [low,map_mul,map_pow,map_sub]

private theorem high_map (q i : ℕ) (x y : ZMod (q^2)) :
    red q (high q i x y) = high q i (red q x) (red q y) := by
  simp only [high,map_mul,map_pow,map_sub]

variable [hp : Fact p.Prime] [hq : Fact q.Prime]

private theorem fold_cross (x y : ZMod (q^2)) (h : q < p)
    (hd : cyclotomic p (ZMod (q^2)) ∣ crossDifference q x y)
    {i : ℕ} (hi : i < p) :
    (crossDifference q x y).coeff i + (crossDifference q x y).coeff (i+p) = 0 := by
  let : Fact (1 < q^2) := ⟨one_lt_pow₀ hq.out.one_lt (by decide)⟩
  refine fold hp.out.pos ?_ ?_ hi
  · have hdeg : (crossDifference q x y).natDegree ≤ 2*q := by
      unfold crossDifference
      compute_degree!
      omega
    omega
  · obtain ⟨f,hf⟩ := hd
    have hu : IsUnit (p : ZMod (q^2)) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow hq.out (by decide : 0 < 2)).mpr
        (hq.out.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq.out hp.out).mpr h.ne))
    have he : eval 1 f = 0 := by
      apply hu.mul_left_cancel
      rw [← eval_one_cyclotomic_prime,← eval_mul,← hf]
      simp [crossDifference,add_comm]
    obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr (show IsRoot f 1 from he)
    rw [hf,hg,C_1,← mul_assoc,cyclotomic_prime_mul_X_sub_one]
    exact dvd_mul_right _ _

private theorem scale_choose (i : ℕ) :
    ((i+1 : ℕ) : ZMod (q^2))*q.choose (i+1) =
    (q : ZMod (q^2)) * (q-1).choose i := by
  have h := Nat.add_one_mul_choose_eq (q-1) i
  rw [Nat.sub_add_cancel hq.out.one_le] at h
  rw [← Nat.cast_mul,← Nat.cast_mul,h,Nat.mul_comm]

private theorem prev_choose {i : ℕ} (hi : i < q) :
    ((q-1).choose i : ZMod q) = (-1)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : (q.choose (i+1) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hq.out.dvd_choose_self (by omega) hi)
    have he := Nat.choose_succ_succ (q-1) i
    rw [show (q-1).succ = q from Nat.sub_add_cancel hq.out.one_le] at he
    rw [he,Nat.cast_add,ih (by omega)] at h
    rw [pow_succ,mul_neg_one]
    exact eq_neg_of_add_eq_zero_right h

private theorem square_far {x y : ZMod (q^2)} (hq3 : 2 < q) (hl : q+4 ≤ p)
    (hd : cyclotomic p (ZMod (q^2)) ∣ crossDifference q x y)
    (hx : red q x ≠ 0) (hy : red q y ≠ 0) :
    (red q x)^2 = (red q y)^2 := by
  have hf := fold_cross x y (by omega : q < p) hd (by omega : q-2 < p)
  have hdeg : (crossDifference q x y).natDegree ≤ 2*q := by
    unfold crossDifference
    compute_degree!
    omega
  rw [coeff_eq_zero_of_natDegree_lt (by omega : (crossDifference q x y).natDegree < q-2+p),
    add_zero,low_coeff x y (by omega),Nat.choose_symm (by omega : 2 ≤ q)] at hf
  have g := congrArg (fun u : ZMod (q^2) => ((1+1 : ℕ) : ZMod (q^2))*u) hf
  change ((1+1 : ℕ) : ZMod (q^2)) * ((q.choose (1+1) : ZMod (q^2)) * low q (q-2) x y) = _ * 0 at g
  rw [← mul_assoc,scale_choose,mul_assoc,mul_zero,redq] at g
  change red q _ = 0 at g
  rw [map_mul,map_natCast,prev_choose (by omega),low_map,pow_one,neg_one_mul,neg_eq_zero] at g
  rw [low,Nat.sub_sub_self (by omega : 2 ≤ q),mul_assoc,mul_assoc ((red q y)^2),
    ← pow_succ,← pow_succ,show q-2+1 = q-1 by omega,ZMod.pow_card_sub_one_eq_one hy,
    ZMod.pow_card_sub_one_eq_one hx,mul_one,mul_one,sub_eq_zero] at g
  exact g

private theorem twin_relation {x y : ZMod (q^2)} (he : p = q+2)
    (hd : cyclotomic p (ZMod (q^2)) ∣ crossDifference q x y)
    (i : ℕ) (hi : i+3 < q) :
    ((i+3 : ℕ) : ZMod q)*low q (i+1) (red q x) (red q y) +
    ((i+1 : ℕ) : ZMod q)*high q (i+3) (red q x) (red q y) = 0 := by
  have hf := fold_cross x y (by omega : q < p) hd (by omega : i+1 < p)
  rw [show i+1+p = (i+3)+q by omega,low_coeff x y (by omega),high_coeff x y (by omega)] at hf
  let a : ZMod (q^2) := ((i+1 : ℕ) : ZMod (q^2))
  let b : ZMod (q^2) := ((i+3 : ℕ) : ZMod (q^2))
  have g : (q : ZMod (q^2)) *
      (b * (q-1).choose i * low q (i+1) x y + a * (q-1).choose (i+2) * high q (i+3) x y) = 0 := by
    calc
      _ = b * (a * (q.choose (i+1) : ZMod (q^2))) * low q (i+1) x y +
          a * (b * (q.choose (i+3) : ZMod (q^2))) * high q (i+3) x y := by
            rw [show a * (q.choose (i+1) : ZMod (q^2)) = _ from scale_choose i,
              show b * (q.choose (i+3) : ZMod (q^2)) = _ from scale_choose (i+2)]
            ring
      _ = a * b * (q.choose (i+1) * low q (i+1) x y + q.choose (i+3) * high q (i+3) x y) := by ring
      _ = 0 := by rw [hf,mul_zero]
  rw [redq] at g
  change red q _ = 0 at g
  simp only [a,b,map_add,map_mul,map_natCast,low_map,high_map,prev_choose (by omega : i < q),
    prev_choose (by omega : i+2 < q),pow_add,neg_one_sq,mul_one] at g
  apply mul_left_cancel₀ (pow_ne_zero i (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod q) ≠ 0)))
  rw [mul_zero,← g]
  ring

private theorem scale_low {x y : ZMod q} (hx : x ≠ 0) (hy : y ≠ 0)
    (i : ℕ) (hi : i+1 ≤ q) :
    (x*y)^i * low q (i+1) x y = y^(2*i+2) - x^(2*i+2) := by
  have e (a : ZMod q) (ha : a ≠ 0) :
      a^i * a^(q-(i+1)) = 1 := by
    rw [← pow_add, show i+(q-(i+1)) = q-1 by omega,ZMod.pow_card_sub_one_eq_one ha]
  calc
    _ = (x^i*x^(q-(i+1)))*y^(2*i+2) - (y^i*y^(q-(i+1)))*x^(2*i+2) := by
      unfold low
      ring
    _ = _ := by rw [e _ hx,e _ hy,one_mul,one_mul]

private theorem scale_high {x y : ZMod q} (hx : x ≠ 0) (hy : y ≠ 0)
    (i : ℕ) (hi : i+2 ≤ q) :
    (x*y)^i * high q (i+2) x y = y^(2*i+2) - x^(2*i+2) := by
  have e (a : ZMod q) (ha : a ≠ 0) :
      a^i * a^(q-(i+2)) * a = 1 := by
    rw [← pow_add,← pow_succ, show i+(q-(i+2))+1 = q-1 by omega,
      ZMod.pow_card_sub_one_eq_one ha]
  calc
    _ = (x^i*x^(q-(i+2))*x)*y^(2*i+2) - (y^i*y^(q-(i+2))*y)*x^(2*i+2) := by
      unfold high
      ring
    _ = _ := by rw [e _ hx,e _ hy,one_mul,one_mul]

private theorem twin_scaled {x y : ZMod (q^2)} (he : p = q+2)
    (hd : cyclotomic p (ZMod (q^2)) ∣ crossDifference q x y)
    (hx : red q x ≠ 0) (hy : red q y ≠ 0) (i : ℕ) (hi : i+3 < q) :
    ((i+3 : ℕ) : ZMod q)*(red q x * red q y)*((red q y)^(2*i+2)-(red q x)^(2*i+2)) +
      ((i+1 : ℕ) : ZMod q)*((red q y)^(2*(i+1)+2)-(red q x)^(2*(i+1)+2)) = 0 := by
  rw [← scale_low hx hy i (by omega),← scale_high hx hy (i+1) (by omega)]
  have r := twin_relation he hd i hi
  calc
    _ = (red q x * red q y)^(i+1) * (((i+3 : ℕ) : ZMod q)*low q (i+1) (red q x) (red q y) +
          ((i+1 : ℕ) : ZMod q)*high q (i+3) (red q x) (red q y)) := by ring
    _ = 0 := by rw [r,mul_zero]

private theorem square_twin {x y : ZMod (q^2)} (hq3 : 2 < q) (he : p = q+2)
    (hd : cyclotomic p (ZMod (q^2)) ∣ crossDifference q x y)
    (hx : red q x ≠ 0) (hy : red q y ≠ 0) :
    (red q x)^2 = (red q y)^2 := by
  by_cases h3 : q = 3
  · have hs (c : ZMod q) (hc : c ≠ 0) : c^2 = 1 := by
      rw [show 2 = q-1 by omega,ZMod.pow_card_sub_one_eq_one hc]
    exact (hs _ hx).trans (hs _ hy).symm
  have h5 : 4 < q := by
    obtain ⟨k,hk⟩ := hq.out.odd_of_ne_two hq3.ne'
    omega
  let a := red q x
  let b := red q y
  have h1 : (3 : ZMod q)*(a*b)*(b^2-a^2) + (b^4-a^4) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMul,Nat.cast_ofNat,Nat.cast_one,one_mul]
      using twin_scaled he hd hx hy 0 (by omega)
  have h2 : (4 : ZMod q)*(a*b)*(b^4-a^4) + 2*(b^6-a^6) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMul,Nat.cast_ofNat]
      using twin_scaled he hd hx hy 1 (by omega)
  have hn : (2 : ZMod q) ≠ 0 := by
    rw [← Nat.cast_two,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hq3
  have h : (2*(a*b))^2 * (b^2-a^2) = 0 := by
    linear_combination h2 - 2*(a^2+b^2-a*b)*h1
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (pow_ne_zero 2 (mul_ne_zero hn (mul_ne_zero hx hy))))).symm

private theorem high_zero {x y : ZMod q} {i : ℕ} (hi : 2 ≤ i) (hi' : i < q)
    (hs : x ≠ 0 → y ≠ 0 → x^2 = y^2) : high q i x y = 0 := by
  by_cases hx : x = 0
  · simp [high,hx,zero_pow (by omega : i ≠ 0)]
  by_cases hy : y = 0
  · simp [high,hy,zero_pow (by omega : i ≠ 0)]
  apply mul_left_cancel₀ (pow_ne_zero (i-2) (mul_ne_zero hx hy))
  have h := scale_high hx hy (i-2) (by omega)
  rw [Nat.sub_add_cancel hi,show 2*(i-2)+2 = 2*(i-1) by omega,pow_mul,pow_mul,hs hx hy,
    sub_self] at h
  rwa [mul_zero]

private theorem same_constant {x y : ZMod (q^2)} (hl : q+2 ≤ p) (ho : Odd p)
    (hd : cyclotomic p (ZMod (q^2)) ∣ crossDifference q x y)
    (hs : red q x ≠ 0 → red q y ≠ 0 → (red q x)^2 = (red q y)^2) :
    x^q*y = y^q*x := by
  have hf := fold_cross x y (by omega : q < p) hd (show 0 < p from hp.out.pos)
  have hz : (crossDifference q x y).coeff p = 0 := by
    have hi : 2 ≤ p-q := by omega
    rw [← Nat.sub_add_cancel (show q ≤ p by omega),high_coeff _ _ (by omega)]
    by_cases h : p-q < q
    · obtain ⟨a,ha⟩ := hq.out.dvd_choose_self (by omega : p-q ≠ 0) h
      rw [ha, Nat.cast_mul, mul_assoc, redq]
      change red q _ = _
      rw [map_mul, high_map, high_zero hi h hs, mul_zero]
    · have hne : q < p-q := by obtain ⟨k,hk⟩ := ho; omega
      rw [Nat.choose_eq_zero_of_lt hne,Nat.cast_zero,zero_mul]
  simpa only [Nat.zero_add,hz,add_zero,low_coeff x y hq.out.pos,low,Nat.sub_zero,
    pow_zero,mul_one,Nat.choose_zero_right,Nat.cast_one,one_mul,sub_eq_zero] using hf

private theorem same_linear {x y : ZMod (q^2)}
    (hs : red q x ≠ 0 → red q y ≠ 0 → (red q x)^2 = (red q y)^2) :
    (q : ZMod (q^2))*x^(q-1)*y*y = (q : ZMod (q^2))*y^(q-1)*x*x := by
  rw [mul_assoc,mul_assoc,mul_assoc,mul_assoc]
  rw [← sub_eq_zero,← mul_sub,redq]
  change red q _ = _
  simp only [map_sub,map_pow,map_mul,sub_eq_zero]
  have hq1 := Nat.sub_ne_zero_of_lt hq.out.one_lt
  by_cases hx : red q x = 0
  · simp [hx,zero_pow hq1]
  by_cases hy : red q y = 0
  · simp [hy,zero_pow hq1]
  rw [ZMod.pow_card_sub_one_eq_one hx,ZMod.pow_card_sub_one_eq_one hy,← sq,← sq,hs hx hy]

/-- If the cross product vanishes on the primitive p-th roots, its
coefficients have the same slope consequence as coefficientwise vanishing.
No lower bound on the gap between odd primes is required. -/
theorem slope {x y : ZMod (q^2)} (hl : 2 < q) (h : q < p)
    (hu : (q : ZMod (q^2))*x ≠ 0 ∨ (q : ZMod (q^2))*y ≠ 0)
    (hd : cyclotomic p (ZMod (q^2)) ∣ crossDifference q x y) :
    x = 0 ∨ y = 0 ∨ x = y ∨ x+y = 0 := by
  have qo := hq.out.odd_of_ne_two hl.ne'
  have po := hp.out.odd_of_ne_two (by omega)
  have dist : p = q+2 ∨ q+4 ≤ p := by
    obtain ⟨_,_⟩ := qo
    obtain ⟨_,_⟩ := po
    omega
  have hs : red q x ≠ 0 → red q y ≠ 0 → (red q x)^2 = (red q y)^2 := by
    rcases dist with he | he
    · exact square_twin hl he hd
    · exact square_far hl he hd
  exact slope_of_coefficients qo hu (same_constant (by omega) po hd hs) (same_linear hs)

/-- The cyclotomic condition in fact forces the entire polynomial to vanish. -/
theorem crossDifference_zero {x y : ZMod (q^2)} (hl : 2 < q) (h : q < p)
    (hu : (q : ZMod (q^2))*x ≠ 0 ∨ (q : ZMod (q^2))*y ≠ 0)
    (hd : cyclotomic p (ZMod (q^2)) ∣ crossDifference q x y) :
    crossDifference q x y = 0 := by
  rcases slope hl h hu hd with rfl | rfl | rfl | hneg
  · simp [crossDifference, mul_pow]
    ring
  · simp [crossDifference, mul_pow]
    ring
  · simp [crossDifference]
  · rw [eq_neg_of_add_eq_zero_right hneg,crossDifference,map_neg,
      show -C x + C x * X = -(C x + -C x * X) by ring,
      show -C x + C x * X^q = -(C x + -C x * X^q) by ring,
      (hq.out.odd_of_ne_two hl.ne').neg_pow]
    ring

#print axioms slope
#print axioms crossDifference_zero

end
end Proofs.Beal.VariableWrap
