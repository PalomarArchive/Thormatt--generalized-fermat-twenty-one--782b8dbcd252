module

public import Proofs.Beal.VariableNumerators
import all Proofs.Beal.VariableNumerators
import Mathlib.Tactic

/-! # Point parameters with the sole conductor requirement q ≠ p -/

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

private theorem away_conductor_ne (hpq : q ≠ p) : ¬(q:ℤ) ∣ (p:ℤ) := by
  rw [Int.natCast_dvd_natCast, Nat.dvd_prime hp.out]
  exact not_or.mpr ⟨hq.out.ne_one, hpq⟩

theorem away_delta_residue [IsCMField K] (hz : IsPrimitiveRoot z p) (hpq : q ≠ p)
    (ρ : O K →+* R) (π : R →+* E) : π (ρ (delta hz)) ≠ 0 := by
  have hp' : (p:E) ≠ 0 := by
    simpa using mt (CharP.intCast_eq_zero_iff E q p).mp (away_conductor_ne hpq)
  have h := map_dvd (π.comp ρ) (delta_dvd hz)
  rw [map_pow,map_natCast] at h
  exact ne_zero_of_dvd_ne_zero (pow_ne_zero _ hp') h

variable [CharZero k]
variable [IsAdicComplete (Ideal.span {(q:R)}) R]
variable [IsDomain R] [CharZero R]
variable [IsCMField K]

private theorem away_axis_pair (hg : 2*g+1=q) (hgpos : 0<g) (hpq : q ≠ p)
    (surj : Function.Surjective π) (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r)
    (ρ : O K →+* R) (hι : Function.Injective ι) (φ : F K →+* k)
    (compat : ∀ y : O K, φ (y:F K) = ι (ρ y)) (hd : (q:R) ∣ x^q+d)
    (hc : φ (constant (D hz) ((D hz)^((q-1)/2+1)/2)) = ι d)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1)
    {y : O K} {ε : ℤ} (hn : a*b ≠ 0) (h : Axis hz q a b u y) (he : ε^2 = 1)
    (hre : (q:ℤ) ∣ a-b-ε*u^q) :
    ∃ (t t₀ r : R) (m : ℕ) (l : E),
      Pair q g π ι φ x S (axisTarget g (π (ρ (delta hz))) (π x))
        (some (D hz*(y:F K)/(u:F K)^2, (D hz)^((q-1)/2+1)*((a:F K)-b)/(2*(u:F K)^q)))
        (some (D hz, (ε:F K)*(D hz)^((q-1)/2+1)/2)) t t₀ r m l := by
  obtain ⟨_,hp,hu',hsum,hQ,curve⟩ := h
  obtain ⟨U,hu,ru,iu⟩ := int_inverse surj ker ι hu'
  obtain ⟨J,hj,_,ij⟩ := int_inverse surj ker ι (two_nondvd hg)
  rw [Int.cast_ofNat] at hj ij
  obtain ⟨m,c,hm,depth,rc⟩ := axis_root ρ hn hp hsum hQ hu ru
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
  exact ⟨t,t₀,r,m,l,hm,diff,hl,mom,py _ nt xt yt,py₀ _ nt₀ xt₀ yt₀⟩

/-- The same global point pair has the prescribed leading tangent at
each compatible place, with a nonzero scalar from the prime field. -/
theorem Global.away_parameters (h : Global hz q a b br P P₀)
    (hg : 2*g+1=q) (hgpos : 0<g) (hpq : q ≠ p)
    (surj : Function.Surjective π) (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r)
    (ρ : O K →+* R) (hι : Function.Injective ι) (φ : F K →+* k)
    (compat : ∀ y : O K, φ (y:F K) = ι (ρ y)) (hd : (q:R) ∣ x^q+d)
    (hc : φ (constant (D hz) (br.scale p q (D hz))) = ι d)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1) :
    ∃ (t t₀ r : R) (m : ℕ) (l : E),
      Pair q g π ι φ x S (br.target g (π (ρ (delta hz))) (π x)) P P₀ t t₀ r m l := by
  cases h with
  | axis u y ε hn h he hre =>
    exact away_axis_pair hg hgpos hpq surj ker ρ hι φ compat hd hc hs hr hn h he hre
  | unramified u y hu h =>
    obtain ⟨_,hsum,hqu,hp',_,_,curve⟩ := h
    have hn : ¬(q:ℤ) ∣ (p:ℤ)^(VariableRealUnit.scale p q)*(a-b) := by
      intro he
      exact difference_unit hg hsum hp' (((Nat.prime_iff_prime_int.mp hq.out).dvd_or_dvd he).resolve_left
        (fun h => away_conductor_ne hpq ((Nat.prime_iff_prime_int.mp hq.out).dvd_of_dvd_pow h)))
    apply infinity hg surj ker hι φ hd hc hs hr (X:=ρ y) hu hqu hn (two_nondvd hg) curve
    · rw [map_div₀,map_pow,map_intCast,compat]
    · simp only [map_div₀,map_mul,map_pow,map_sub,map_ofNat,map_intCast,map_natCast,
        Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_ofNat,Int.cast_natCast]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
  | ramified u y hu h =>
    obtain ⟨_,hsum,hqu,hp',_,_,curve⟩ := h
    have hn : ¬(q:ℤ) ∣ 2^(q-1)*(a-b) := by
      intro he
      exact difference_unit hg hsum hp' (((Nat.prime_iff_prime_int.mp hq.out).dvd_or_dvd he).resolve_left
        (fun h => two_nondvd hg ((Nat.prime_iff_prime_int.mp hq.out).dvd_of_dvd_pow h)))
    have h1 : ¬(q:ℤ) ∣ 1 := (Nat.prime_iff_prime_int.mp hq.out).not_dvd_one
    apply infinity hg surj ker hι φ hd hc hs hr (X:=4*ρ y) hu hqu hn h1 curve
    · rw [map_div₀,map_mul,map_ofNat,compat,map_pow,map_intCast,map_mul,map_ofNat]
    · simp only [map_div₀,map_mul,map_pow,map_sub,map_ofNat,map_intCast,Int.cast_mul,Int.cast_pow,
        Int.cast_sub,Int.cast_ofNat,Int.cast_one,inv_one,mul_one]

#print axioms choose_points

#print axioms away_delta_residue
#print axioms Global.away_parameters

end
end Proofs.Beal.VariableCusp
