module

public import Proofs.Beal.VariableAwayNumerators
import all Proofs.Beal.VariableAwayNumerators
import all Proofs.Beal.VariableNumerators
import Mathlib.Tactic

/-! # Choosing the division depth before localizing a point pair

The depth depends only on the two integer bases, the branch and q.
On the axis extracting a q-th root near one costs a single power of q.
At infinity the denominator u gives the depth. Its q-th power equals
the sum up to a factor prime to q, even on the ramified branch.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp
open NumberField VariableRealFactor VariableSubstitution
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {R E k L : Type*} [CommRing R] [Field E] [Field k] [Field L]
variable {K : Type*} [Field K] [NumberField K] {p q g : ℕ} [hp : Fact p.Prime]
variable {z : K} {hz : IsPrimitiveRoot z p} {a b u : ℤ}
variable {br : Branch} {P P₀ : Option (F K × F K)}
variable [hq : Fact q.Prime]
variable {π : R →+* E} {ι : R →+* k} {x d : R} {S : R → R} [CharP E q]

/-- A common integer depth for every compatible localization. -/
def Branch.depth (br : Branch) (q : ℕ) (a b : ℤ) : ℕ :=
  match br with
  | .axis => multiplicity (q:ℤ) (a*b) - 1
  | .unramified | .ramified => multiplicity (q:ℤ) (a+b) / q

/-- Removing the conductor factor at infinity does not change the q-adic order. -/
theorem depth_of_sum {c : ℤ} (hu : u ≠ 0) (hc : ¬ (q:ℤ) ∣ c) (hs : a+b = c*u^q) :
    multiplicity (q:ℤ) (a+b) / q = multiplicity (q:ℤ) u := by
  have nc : c ≠ 0 := fun e => hc (e ▸ dvd_zero _)
  have ne := hq.out.ne_one
  have fin : FiniteMultiplicity (q:ℤ) (c*u^q) := Int.finiteMultiplicity_iff.mpr
    ⟨by simpa, mul_ne_zero nc (pow_ne_zero _ hu)⟩
  have prime := Nat.prime_iff_prime_int.mp hq.out
  rw [hs, multiplicity_mul prime fin, multiplicity_eq_zero_of_not_dvd hc, zero_add,
    multiplicity_pow prime, Nat.mul_div_cancel_left _ hq.out.pos]

private theorem fixed_depth (π : R →+* E) {n : ℕ} (hu : u ≠ 0) (hd : (q:ℤ)^n ∣ u) :
    ∃ r : R, n ≤ multiplicity (q:ℤ) u ∧ (u:R) = q^(multiplicity (q:ℤ) u)*r ∧
      (π r)^(q-1) = 1 := by
  have ne := hq.out.ne_one
  have fin : FiniteMultiplicity (q:ℤ) u := Int.finiteMultiplicity_iff.mpr ⟨by simpa,hu⟩
  obtain ⟨v,hv,hn⟩ := fin.exists_eq_pow_mul_and_not_dvd
  refine ⟨(v:R),fin.pow_dvd_iff_le_multiplicity.mp hd,?_,?_⟩
  · simpa only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] using congrArg (Int.cast (R:=R)) hv
  · rw [map_intCast]
    exact prime_residue hn

private theorem fixed_axis_root (ρ : O K →+* R) {y : O K} {U : R}
    (hn : a*b ≠ 0) (hp : (q:ℤ)^2 ∣ a*b) (hs : a+b = u^q)
    (hQ : quadratic hz a b = y^q) (hu : (u:R)*U = 1) (ru : π U ^ (q-1) = 1) :
    ∃ c : R, 1 ≤ Branch.axis.depth q a b ∧
      (ρ y * U^2)^q = 1 - ρ (delta hz)*(q:R)^(Branch.axis.depth q a b+1)*c ∧
      π c ^ (q-1) = 1 := by
  obtain ⟨r,hm,hr,rr⟩ := fixed_depth π hn hp
  have e : Branch.axis.depth q a b + 1 = multiplicity (q:ℤ) (a*b) := by
    unfold Branch.depth
    dsimp
    omega
  rw [← e] at hr hm
  have h : ρ y ^ q = ((a:R)+b)^2 - ρ (delta hz) * ((a*b:ℤ):R) := by
    rw [← map_pow, ← hQ]
    simp only [quadratic, map_sub, map_add, map_pow, map_mul, map_intCast, Int.cast_mul]
  rw [← Int.cast_add, hs, Int.cast_pow, hr] at h
  refine ⟨r*U^(2*q),by omega,?_,?_⟩
  · rw [mul_pow, h, ← pow_mul, ← pow_mul, Nat.mul_comm q 2]
    calc
      _ = ((u:R)*U)^(2*q) - ρ (delta hz)*(q:R)^(Branch.axis.depth q a b+1)*(r*U^(2*q)) := by rw [mul_pow]; ring
      _ = _ := by rw [hu, one_pow]
  · rw [map_mul, mul_pow, rr, map_pow, pow_right_comm (π U) (2*q) (q-1), ru, one_pow, mul_one]

variable [CharZero k]
variable [IsAdicComplete (Ideal.span {(q:R)}) R]
variable [IsDomain R] [CharZero R]

private theorem fixed_infinity (hg : 2*g+1=q) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (hι : Function.Injective ι) (φ : L →+* k)
    (hd : (q:R) ∣ x^q+d) {e A B : L} (hc : φ e = ι d)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1)
    {X : R} {n w : ℤ} (hu : u ≠ 0) (hqu : (q:ℤ) ∣ u)
    (hn : ¬ (q:ℤ) ∣ n) (hw : ¬ (q:ℤ) ∣ w) (curve : B^2 = A^q+e)
    (hx : φ A = ι X / (u:k)^2) (hy : φ B = (n:k)*(w:k)⁻¹ / (u:k)^q) :
    ∃ (t t₀ r : R) (l : E),
      Pair q g π ι φ x S infinityTarget (some (A,B)) none t t₀ r (multiplicity (q:ℤ) u) l := by
  obtain ⟨z,_,rz,iz⟩ := int_inverse surj ker ι hw
  let Y := (n:R)*z
  have ry : π Y ^ (q-1) = 1 := by
    dsimp only [Y]
    rw [map_mul, map_intCast, mul_pow, prime_residue hn, rz, mul_one]
  obtain ⟨cy,py⟩ := scaled hι φ (Y:=Y) (x:=x) (S:=S) hu hc curve hx (by
    dsimp only [Y]
    rw [map_mul, map_intCast, iz, hy])

  have two := hq.out.two_le
  have ny : π Y ≠ 0 := by intro h; rw [h, zero_pow (by omega)] at ry; exact zero_ne_one ry
  obtain ⟨v,nv,xv,yv,rv⟩ := inverse_parameter hg surj ker hd hs hr cy ny
  have hv : π v ^ (q-1) = 1 := by
    apply (frobenius E q).injective
    rw [frobenius_def,map_one,pow_right_comm]
    simpa only [mul_pow, ry, one_mul, one_pow] using congrArg (fun a : E => a^(q-1)) rv
  obtain ⟨c,hm,uc,rc⟩ := fixed_depth π hu (n:=1) (by simpa only [pow_one] using hqu)
  refine ⟨(u:R)*v,0,c*v,π (c*v),hm,?_,?_,?_,?_,rfl⟩
  · rw [sub_zero,uc,mul_assoc]
  · rw [map_mul,mul_pow,rc,hv,one_mul]
  · intro j _
    by_cases hj : j=0
    · simp [hj,infinityTarget]
    · simp [hj,infinityTarget,zero_pow (show 2*j ≠ 0 by omega)]
  · apply py _ (mul_ne_zero (Int.cast_ne_zero.mpr hu) nv)
    · rw [mul_pow,mul_left_comm,xv,mul_one]
    · rw [mul_pow,mul_left_comm,yv]

variable [IsCMField K]

private theorem fixed_axis_pair (hg : 2*g+1=q) (hgpos : 0<g) (hpq : q ≠ p)
    (surj : Function.Surjective π) (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r)
    (ρ : O K →+* R) (hι : Function.Injective ι) (φ : F K →+* k)
    (compat : ∀ y : O K, φ (y:F K) = ι (ρ y)) (hd : (q:R) ∣ x^q+d)
    (hc : φ (constant (D hz) ((D hz)^((q-1)/2+1)/2)) = ι d)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1)
    {y : O K} {ε : ℤ} (hn : a*b ≠ 0) (h : Axis hz q a b u y) (he : ε^2 = 1)
    (hre : (q:ℤ) ∣ a-b-ε*u^q) :
    ∃ (t t₀ r : R) (l : E),
      Pair q g π ι φ x S (axisTarget g (π (ρ (delta hz))) (π x))
        (some (D hz*(y:F K)/(u:F K)^2, (D hz)^((q-1)/2+1)*((a:F K)-b)/(2*(u:F K)^q)))
        (some (D hz, (ε:F K)*(D hz)^((q-1)/2+1)/2)) t t₀ r (Branch.axis.depth q a b) l := by
  obtain ⟨_,hp,hu',hsum,hQ,curve⟩ := h
  obtain ⟨U,hu,ru,iu⟩ := int_inverse surj ker ι hu'
  obtain ⟨J,hj,_,ij⟩ := int_inverse surj ker ι (two_nondvd hg)
  rw [Int.cast_ofNat] at hj ij
  obtain ⟨c,hm,depth,rc⟩ := fixed_axis_root ρ hn hp hsum hQ hu ru
  let δ := ρ (delta hz)
  have hD : φ (D hz) = ι δ := compat _
  let v := ρ y * U^2
  let Y := δ^(g+1) * ((a:R)-b) * J * U^q
  let Y₀ := (ε:R) * δ^(g+1) * J
  have y₀ : Y₀*2 = (ε:R)*δ^(g+1) := by
    dsimp only [Y₀]
    rw [mul_assoc, mul_comm J, hj, mul_one]
  have re : (a:E) - b = (ε:E)*(u:E)^q := by
    have e := (CharP.intCast_eq_zero_iff E q _).mpr hre
    rwa [Int.cast_sub, Int.cast_sub, Int.cast_mul, Int.cast_pow, sub_eq_zero] at e
  have ry : π Y = π Y₀ := by
    have hU : (u:E)*π U = 1 := by rw [← map_intCast π, ← map_mul, hu, map_one]
    simp only [Y, Y₀, map_mul, map_pow, map_intCast, map_sub, re]
    calc
      _ = (ε:E)*π δ^(g+1)*π J*((u:E)*π U)^q := by rw [mul_pow]; ring
      _ = _ := by rw [hU,one_pow,mul_one]
  have hA : φ (D hz*(y:F K)/(u:F K)^2) = ι (δ*v) := by
    rw [map_div₀, map_mul, hD, compat, map_pow, map_intCast]
    simp only [v, map_mul, map_pow, iu, div_eq_mul_inv, inv_pow, mul_assoc]
  have hB : φ ((D hz)^((q-1)/2+1)*((a:F K)-b)/(2*(u:F K)^q)) = ι Y := by
    rw [map_div₀, map_mul, map_pow, hD, show (q-1)/2=g by omega]
    simp only [Y, map_mul, map_pow, map_sub, map_intCast, map_ofNat, ij, iu]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  obtain ⟨cy,py⟩ := unscaled hι φ (x:=x) (S:=S) hc curve hA hB
  have eF : (ε:F K)^2 = 1 := by rw [← Int.cast_pow, he, Int.cast_one]
  have ref := axis_reference (show Odd q from ⟨g,hg.symm⟩) (D_ne_zero hz) eF
  have hB₀ : φ ((ε:F K)*(D hz)^((q-1)/2+1)/2) = ι Y₀ := by
    rw [map_div₀, map_mul, map_intCast, map_pow, hD, show (q-1)/2=g by omega]
    simp only [Y₀, map_mul, map_pow, map_intCast, map_ofNat, ij, div_eq_mul_inv]
  obtain ⟨cy₀,py₀⟩ := unscaled hι φ (x:=x) (S:=S) hc ref hD hB₀
  have eR : (ε:R)^2 = 1 := by rw [← Int.cast_pow,he,Int.cast_one]
  obtain ⟨t,t₀,r,l,diff,hl,nt,nt₀,xt,yt,xt₀,yt₀,mom⟩ :=
    axis_parameter hg hgpos surj ker hd hs hr (away_delta_residue hz hpq ρ π) eR y₀ ry cy cy₀ depth rc
  exact ⟨t,t₀,r,l,hm,diff,hl,mom,py _ nt xt yt,py₀ _ nt₀ xt₀ yt₀⟩

/-- All places admit the required parameters at the very same depth.
Only the representing parameters and their residue scalar are chosen locally. -/
theorem Global.common_parameters (h : Global hz q a b br P P₀)
    (hg : 2*g+1=q) (hgpos : 0<g) (hpq : q ≠ p)
    (surj : Function.Surjective π) (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r)
    (ρ : O K →+* R) (hι : Function.Injective ι) (φ : F K →+* k)
    (compat : ∀ y : O K, φ (y:F K) = ι (ρ y)) (hd : (q:R) ∣ x^q+d)
    (hc : φ (constant (D hz) (br.scale p q (D hz))) = ι d)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1) :
    ∃ (t t₀ r : R) (l : E),
      Pair q g π ι φ x S (br.target g (π (ρ (delta hz))) (π x)) P P₀ t t₀ r (br.depth q a b) l := by
  cases h with
  | axis u y ε hn h he hre =>
    exact fixed_axis_pair hg hgpos hpq surj ker ρ hι φ compat hd hc hs hr hn h he hre
  | unramified u y hu h =>
    obtain ⟨_,hsum,hqu,hp',eq,_,curve⟩ := h
    have hn : ¬(q:ℤ) ∣ (p:ℤ)^(VariableRealUnit.scale p q)*(a-b) := by
      intro he
      exact difference_unit hg hsum hp' (((Nat.prime_iff_prime_int.mp hq.out).dvd_or_dvd he).resolve_left
        (fun h => away_conductor_ne hpq ((Nat.prime_iff_prime_int.mp hq.out).dvd_of_dvd_pow h)))
    have dep := depth_of_sum hu ((Nat.prime_iff_prime_int.mp hq.out).not_dvd_one)
      (a:=a) (b:=b) (by simpa using eq)
    simp only [Branch.depth,dep]
    apply fixed_infinity hg surj ker hι φ hd hc hs hr (X:=ρ y) hu hqu hn (two_nondvd hg) curve
    · rw [map_div₀,map_pow,map_intCast,compat]
    · simp only [map_div₀,map_mul,map_pow,map_sub,map_ofNat,map_intCast,map_natCast,
        Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_ofNat,Int.cast_natCast]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
  | ramified u y hu h =>
    obtain ⟨_,hsum,hqu,hp',eq,_,curve⟩ := h
    have hn : ¬(q:ℤ) ∣ 2^(q-1)*(a-b) := by
      intro he
      exact difference_unit hg hsum hp' (((Nat.prime_iff_prime_int.mp hq.out).dvd_or_dvd he).resolve_left
        (fun h => two_nondvd hg ((Nat.prime_iff_prime_int.mp hq.out).dvd_of_dvd_pow h)))
    have h1 : ¬(q:ℤ) ∣ 1 := (Nat.prime_iff_prime_int.mp hq.out).not_dvd_one
    have dep := depth_of_sum hu (fun h => away_conductor_ne hpq
      ((Nat.prime_iff_prime_int.mp hq.out).dvd_of_dvd_pow h)) eq
    simp only [Branch.depth,dep]
    apply fixed_infinity hg surj ker hι φ hd hc hs hr (X:=4*ρ y) hu hqu hn h1 curve
    · rw [map_div₀,map_mul,map_ofNat,compat,map_pow,map_intCast,map_mul,map_ofNat]
    · simp only [map_div₀,map_mul,map_pow,map_sub,map_ofNat,map_intCast,Int.cast_mul,Int.cast_pow,
        Int.cast_sub,Int.cast_ofNat,Int.cast_one,inv_one,mul_one]

#print axioms depth_of_sum
#print axioms Global.common_parameters

end
end Proofs.Beal.VariableCusp
