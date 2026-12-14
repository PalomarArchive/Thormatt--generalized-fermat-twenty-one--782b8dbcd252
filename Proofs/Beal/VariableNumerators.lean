module

public import Proofs.Beal.VariableParameters
public import Proofs.Beal.VariableSubstitution
import Mathlib.Tactic

/-! # Global point pairs and their local parameters

Choose the two global points, including the sign on the axis, before
choosing an embedding. Every compatible local embedding realizes that
same pair on the translated disk. Clearing the denominators gives the
prime-field normalization of the tangent vector.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp
open NumberField VariableRealFactor VariableSubstitution
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

inductive Branch where
  | axis
  | unramified
  | ramified
  deriving DecidableEq

variable {R E k L : Type*} [CommRing R] [Field E] [Field k] [Field L]

def Branch.scale (br : Branch) (p q : ℕ) (δ : L) : L :=
  match br with
  | .axis => δ^((q-1)/2+1)/2
  | .unramified => (p:L)^(VariableRealUnit.scale p q)/2
  | .ramified => 2^(q-1)*(p:L)^(q-1)

def Branch.target (br : Branch) (g : ℕ) (δ x : E) : ℕ → E :=
  match br with
  | .axis => axisTarget g δ x
  | _ => infinityTarget

/-- The missing affine point denotes infinity. -/
def OnCurve (q : ℕ) (e : L) : Option (L × L) → Prop
  | none => True
  | some (A,B) => A^q = B^2-e

def Represents (q : ℕ) (ι : R →+* k) (φ : L →+* k) (x : R) (S : R → R)
    (t : R) : Option (L × L) → Prop
  | none => t = 0
  | some (A,B) => t ≠ 0 ∧ φ A = pointX ι x t ∧ φ B = pointY q ι S t

structure Pair (q g : ℕ) (π : R →+* E) (ι : R →+* k) (φ : L →+* k)
    (x : R) (S : R → R) (target : ℕ → E) (P P₀ : Option (L × L))
    (t t₀ r : R) (m : ℕ) (l : E) : Prop where
  positive : 1 ≤ m
  difference : t-t₀ = (q:R)^m*r
  scalar : l^(q-1) = 1
  moments : ∀ j < g, π r * π t₀^(2*j) = l*target j
  point : Represents q ι φ x S t P
  point₀ : Represents q ι φ x S t₀ P₀

variable {K : Type*} [Field K] [NumberField K] {p q g : ℕ} [hp : Fact p.Prime]
variable {z : K} {hz : IsPrimitiveRoot z p} {a b u : ℤ}

/-- Evidence fixing the point pair globally. The sign is chosen by an
integer divisibility condition independent of the local place. -/
inductive Global (hz : IsPrimitiveRoot z p) (q : ℕ) (a b : ℤ) :
    Branch → Option (F K × F K) → Option (F K × F K) → Prop where
  | axis (u : ℤ) (y : O K) (ε : ℤ) (hn : a*b ≠ 0) (h : Axis hz q a b u y)
      (he : ε^2 = 1) (hr : (q:ℤ) ∣ a-b-ε*u^q) :
      Global hz q a b .axis
        (some (D hz*(y:F K)/(u:F K)^2, (D hz)^((q-1)/2+1)*((a:F K)-b)/(2*(u:F K)^q)))
        (some (D hz, (ε:F K)*(D hz)^((q-1)/2+1)/2))
  | unramified (u : ℤ) (y : O K) (hu : u ≠ 0) (h : Unramified hz q a b u y) :
      Global hz q a b .unramified
        (some ((y:F K)/(u:F K)^2, (p:F K)^(VariableRealUnit.scale p q)*((a:F K)-b)/(2*(u:F K)^q))) none
  | ramified (u : ℤ) (y : O K) (hu : u ≠ 0) (h : Ramified hz q a b u y) :
      Global hz q a b .ramified
        (some (4*(y:F K)/(u:F K)^2, 2^(q-1)*((a:F K)-b)/(u:F K)^q)) none

variable {br : Branch} {P P₀ : Option (F K × F K)}

theorem Global.onCurve [IsCMField K] (h : Global hz q a b br P P₀) (ho : Odd q) :
    OnCurve q (constant (D hz) (br.scale p q (D hz))) P ∧
    OnCurve q (constant (D hz) (br.scale p q (D hz))) P₀ := by
  cases h with
  | axis u y ε _ h he _ =>
    have ref := axis_reference ho (D_ne_zero hz)
      (show (ε:F K)^2=1 by rw [← Int.cast_pow,he,Int.cast_one])
    simp only [OnCurve, Branch.scale, h.2.2.2.2.2, ref, add_sub_cancel_right, and_self]
  | unramified u y _ h =>
    simp only [OnCurve, Branch.scale, h.2.2.2.2.2.2, add_sub_cancel_right, and_self]
  | ramified u y _ h =>
    simp only [OnCurve, Branch.scale, h.2.2.2.2.2.2, add_sub_cancel_right, and_self]

variable [hq : Fact q.Prime]

theorem choose_points (hz : IsPrimitiveRoot z p) (hn : a*b ≠ 0) (points : Points hz q a b) :
    ∃ (br : Branch) (P P₀ : Option (F K × F K)), Global hz q a b br P P₀ := by
  obtain ⟨_,u,y,hu,_,h⟩ := points
  rcases h with ax|un|ra
  · have hd := (dvd_pow_self (q:ℤ) (by decide : 2 ≠ 0)).trans ax.2.1
    rcases (Nat.prime_iff_prime_int.mp hq.out).dvd_or_dvd hd with ha|hb
    · refine ⟨_,_,_,.axis u y (-1) hn ax (by decide) ?_⟩
      rw [← ax.2.2.2.1, show a-b-(-1)*(a+b) = a*2 by ring]
      exact dvd_mul_of_dvd_left ha _
    · refine ⟨_,_,_,.axis u y 1 hn ax (by decide) ?_⟩
      rw [← ax.2.2.2.1, show a-b-1*(a+b) = b*(-2) by ring]
      exact dvd_mul_of_dvd_left hb _
  · exact ⟨_,_,_,.unramified u y hu un⟩
  · exact ⟨_,_,_,.ramified u y hu ra⟩

variable {π : R →+* E} {ι : R →+* k} {x d : R} {S : R → R} [CharP E q]

private theorem conductor_ne (hpq : q<p) : ¬(q:ℤ) ∣ (p:ℤ) := by
  rw [Int.natCast_dvd_natCast, Nat.dvd_prime hp.out]
  exact not_or.mpr ⟨hq.out.ne_one, hpq.ne⟩

theorem delta_residue [IsCMField K] (hz : IsPrimitiveRoot z p) (hpq : q<p)
    (ρ : O K →+* R) (π : R →+* E) : π (ρ (delta hz)) ≠ 0 := by
  have hp' : (p:E) ≠ 0 := by
    simpa using mt (CharP.intCast_eq_zero_iff E q p).mp (conductor_ne hpq)
  have h := map_dvd (π.comp ρ) (delta_dvd hz)
  rw [map_pow,map_natCast] at h
  exact ne_zero_of_dvd_ne_zero (pow_ne_zero _ hp') h

private theorem two_nondvd (hg : 2*g+1=q) : ¬(q:ℤ) ∣ 2 := by
  have := hq.out.two_le
  exact_mod_cast (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (show 2<q by omega))

private theorem difference_unit (hg : 2*g+1=q) (hs : (q:ℤ)^2 ∣ a+b)
    (h : ¬ (q:ℤ) ∣ a*b) : ¬ (q:ℤ) ∣ a-b := by
  intro hd
  have h₂ : (q:ℤ) ∣ 2*a := by
    rw [show 2*a = (a+b)+(a-b) by ring]
    exact dvd_add ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hs) hd
  have ha := ((Nat.prime_iff_prime_int.mp hq.out).dvd_or_dvd h₂).resolve_left (two_nondvd hg)
  exact h (dvd_mul_of_dvd_left ha _)

variable [CharZero k]

omit [Fact q.Prime] in
private theorem scaled (hι : Function.Injective ι) (φ : L →+* k) {e A B : L}
    {X Y : R} (hu : u ≠ 0) (hc : φ e = ι d) (curve : B^2 = A^q+e)
    (hx : φ A = ι X / (u:k)^2) (hy : φ B = ι Y / (u:k)^q) :
    Y^2 = X^q + d * (u:R)^(2*q) ∧
      ∀ t : R, t ≠ 0 → (X-x*(u:R)^2)*t^2 = (u:R)^2 →
        Y*t^q = (u:R)^q*S t → Represents q ι φ x S t (some (A,B)) := by
  have nu : (u:k) ≠ 0 := Int.cast_ne_zero.mpr hu
  constructor
  · apply hι
    have H := congrArg φ curve
    rw [map_pow, map_add, map_pow, hc, hx, hy, div_pow, div_pow, ← pow_mul, ← pow_mul,
      Nat.mul_comm q 2] at H
    rw [map_pow, map_add, map_pow, map_mul, map_pow, map_intCast]
    field_simp at H
    linear_combination H
  · intro t ht xt yt
    have nt := (map_ne_zero_iff ι hι).mpr ht
    refine ⟨ht,?_,?_⟩
    · have e := congrArg ι xt
      simp only [map_mul, map_sub, map_pow, map_intCast] at e
      rw [hx,pointX]
      field_simp
      linear_combination e
    · have e := congrArg ι yt
      simp only [map_mul, map_pow, map_intCast] at e
      rw [hy,pointY,div_eq_div_iff (pow_ne_zero _ nu) (pow_ne_zero _ nt),mul_comm (ι (S t))]
      exact e

omit [Fact q.Prime] in
private theorem unscaled (hι : Function.Injective ι) (φ : L →+* k) {e A B : L}
    {X Y : R} (hc : φ e = ι d) (curve : B^2 = A^q+e) (hx : φ A = ι X) (hy : φ B = ι Y) :
    Y^2 = X^q+d ∧ ∀ t : R, t ≠ 0 → (X-x)*t^2 = 1 →
      Y*t^q = S t → Represents q ι φ x S t (some (A,B)) := by
  simpa only [Int.cast_one, one_pow, mul_one, one_mul] using
    scaled hι φ (u:=1) (x:=x) (S:=S) (X:=X) (Y:=Y) one_ne_zero hc curve
      (by rw [Int.cast_one, one_pow, div_one, hx]) (by rw [Int.cast_one, one_pow, div_one, hy])

variable [IsAdicComplete (Ideal.span {(q:R)}) R]

omit [CharZero k] in
private theorem int_inverse (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (ι : R →+* k) {n : ℤ} (hn : ¬ (q:ℤ) ∣ n) :
    ∃ z : R, (n:R)*z = 1 ∧ π z ^ (q-1) = 1 ∧ ι z = (n:k)⁻¹ := by
  have nz : π (n:R) ≠ 0 := by rw [map_intCast]; exact mt (CharP.intCast_eq_zero_iff E q n).mp hn
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp (unit_of_residue surj ker nz)
  refine ⟨z,hz,?_,?_⟩
  · have e := congrArg π hz
    rw [map_mul,map_intCast,map_one] at e
    simpa only [mul_pow, prime_residue hn, one_mul, one_pow] using
      congrArg (fun a : E => a^(q-1)) e
  · apply eq_inv_of_mul_eq_one_right
    rw [← map_intCast ι, ← map_mul, hz, map_one]

variable [IsDomain R] [CharZero R]

private theorem infinity (hg : 2*g+1=q) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (hι : Function.Injective ι) (φ : L →+* k)
    (hd : (q:R) ∣ x^q+d) {e A B : L} (hc : φ e = ι d)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1)
    {X : R} {n w : ℤ} (hu : u ≠ 0) (hqu : (q:ℤ) ∣ u)
    (hn : ¬ (q:ℤ) ∣ n) (hw : ¬ (q:ℤ) ∣ w) (curve : B^2 = A^q+e)
    (hx : φ A = ι X / (u:k)^2) (hy : φ B = (n:k)*(w:k)⁻¹ / (u:k)^q) :
    ∃ (t t₀ r : R) (m : ℕ) (l : E),
      Pair q g π ι φ x S infinityTarget (some (A,B)) none t t₀ r m l := by
  obtain ⟨z,_,rz,iz⟩ := int_inverse surj ker ι hw
  let Y := (n:R)*z
  have ry : π Y ^ (q-1) = 1 := by
    dsimp only [Y]
    rw [map_mul, map_intCast, mul_pow, prime_residue hn, rz, mul_one]
  obtain ⟨cy,py⟩ := scaled hι φ (Y:=Y) (x:=x) (S:=S) hu hc curve hx (by
    dsimp only [Y]
    rw [map_mul, map_intCast, iz, hy])
  obtain ⟨m,r,t,hm,diff,rr,nt,xt,yt,mom⟩ := infinity_parameter hg surj ker hd hs hr hu hqu cy ry
  exact ⟨t,0,r,m,π r,hm,by rw [sub_zero,diff],rr,mom,py _ nt xt yt,rfl⟩

omit [IsAdicComplete (Ideal.span {(q:R)}) R] [IsDomain R] [CharZero R] in
private theorem axis_root (ρ : O K →+* R) {y : O K} {U : R}
    (hn : a*b ≠ 0) (hp : (q:ℤ)^2 ∣ a*b) (hs : a+b = u^q)
    (hQ : quadratic hz a b = y^q) (hu : (u:R)*U = 1) (ru : π U ^ (q-1) = 1) :
    ∃ (m : ℕ) (c : R), 1 ≤ m ∧ (ρ y * U^2)^q = 1 - ρ (delta hz)*(q:R)^(m+1)*c ∧
      π c ^ (q-1) = 1 := by
  obtain ⟨m,r,hm,hr,rr⟩ := axis_depth π hn hp
  have h : ρ y ^ q = ((a:R)+b)^2 - ρ (delta hz) * ((a*b:ℤ):R) := by
    rw [← map_pow, ← hQ]
    simp only [quadratic, map_sub, map_add, map_pow, map_mul, map_intCast, Int.cast_mul]
  rw [← Int.cast_add, hs, Int.cast_pow, hr] at h
  refine ⟨m,r*U^(2*q),hm,?_,?_⟩
  · rw [mul_pow, h, ← pow_mul, ← pow_mul, Nat.mul_comm q 2]
    calc
      _ = ((u:R)*U)^(2*q) - ρ (delta hz)*(q:R)^(m+1)*(r*U^(2*q)) := by rw [mul_pow]; ring
      _ = _ := by rw [hu, one_pow]
  · rw [map_mul, mul_pow, rr, map_pow, pow_right_comm (π U) (2*q) (q-1), ru, one_pow, mul_one]

variable [IsCMField K]

private theorem axis_pair (hg : 2*g+1=q) (hgpos : 0<g) (hpq : q<p)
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
    axis_parameter hg hgpos surj ker hd hs hr (delta_residue hz hpq ρ π) eR y₀ ry cy cy₀ depth rc
  exact ⟨t,t₀,r,m,l,hm,diff,hl,mom,py _ nt xt yt,py₀ _ nt₀ xt₀ yt₀⟩

/-- The same global point pair has the prescribed leading tangent at
each compatible place, with a nonzero scalar from the prime field. -/
theorem Global.parameters (h : Global hz q a b br P P₀)
    (hg : 2*g+1=q) (hgpos : 0<g) (hpq : q<p)
    (surj : Function.Surjective π) (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r)
    (ρ : O K →+* R) (hι : Function.Injective ι) (φ : F K →+* k)
    (compat : ∀ y : O K, φ (y:F K) = ι (ρ y)) (hd : (q:R) ∣ x^q+d)
    (hc : φ (constant (D hz) (br.scale p q (D hz))) = ι d)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1) :
    ∃ (t t₀ r : R) (m : ℕ) (l : E),
      Pair q g π ι φ x S (br.target g (π (ρ (delta hz))) (π x)) P P₀ t t₀ r m l := by
  cases h with
  | axis u y ε hn h he hre =>
    exact axis_pair hg hgpos hpq surj ker ρ hι φ compat hd hc hs hr hn h he hre
  | unramified u y hu h =>
    obtain ⟨_,hsum,hqu,hp',_,_,curve⟩ := h
    have hn : ¬(q:ℤ) ∣ (p:ℤ)^(VariableRealUnit.scale p q)*(a-b) := by
      intro he
      exact difference_unit hg hsum hp' (((Nat.prime_iff_prime_int.mp hq.out).dvd_or_dvd he).resolve_left
        (fun h => conductor_ne hpq ((Nat.prime_iff_prime_int.mp hq.out).dvd_of_dvd_pow h)))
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
#print axioms Global.onCurve
#print axioms Global.parameters

end
end Proofs.Beal.VariableCusp
