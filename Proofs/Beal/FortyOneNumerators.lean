module

public import Proofs.Beal.FortyOneReduction
public import Proofs.Beal.FortyOneAxis
public import Proofs.Beal.FortyOneCurves
public import Proofs.Beal.FortyOneLocalPower
import Mathlib.Tactic

/-! # Real points and their leading local parameters

The two diagonals have reference parameter zero. On the axis the sign
of the reference ordinate is determined by the numerator divisible by
seven. Both parameters are tracked through the same real embedding.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneNumerators

open FortyOneWitt (K W residue)
open FortyOneFields (E embedding integerFrob)
open FortyOneIntegral (Ambient Unramified phi)
open FortyOneCharacter (Branch)
open FortyOneWittPoints (gamma beta origin S)
open FortyOneTangents (tangent)
open FortyOneRealFactor (realTrace integralTrace O)
open FortyOneBases (realMap wittMap wittMap_fixed wittTrace)
open FortyOneCurves (scale)
open FortyOneBranches (ratioSquared)
open FortyOneLocalPower (incl)
noncomputable section
set_option maxRecDepth 6000

local notation "F" => FortyOneRealFactor.K

def δ : W := 2 - wittTrace

def RealParameter (b : Branch) (s : W) : Prop :=
  s = 0 ∨ s ≠ 0 ∧ ∃ A B : F,
    A^7 = B^2 - scale b realTrace ^ 2 * ratioSquared realTrace ∧
    (embedding (realMap A : E) - incl (origin b)) * incl s ^ 2 = 1 ∧
    embedding (realMap B : E) * incl s ^ 7 = incl (S b s)

structure Pair (b : Branch) (t t₀ r : W) (m : ℕ) (l : K) : Prop where
  positive : 1 ≤ m
  difference : t-t₀ = 7^m*r
  fixed : integerFrob t = t
  fixed₀ : integerFrob t₀ = t₀
  scalar : l^6 = 1
  moments : ∀ i : ℕ, i = 1 ∨ i = 3 ∨ i = 5 →
    residue r*(residue t₀)^(i-1) = l*tangent i b (residue δ) (residue (gamma b))
  point : RealParameter b t
  point₀ : RealParameter b t₀

private def f : F →+* Ambient := embedding.comp FortyOneBases.intoE

private theorem f_integral (y : O) : f (y : F) = incl (wittMap y) :=
  (FortyOneBases.wittMap_compatible y).symm

private theorem trace : wittMap integralTrace = wittTrace := FortyOneBases.wittMap_trace

private theorem f_delta : f (2-realTrace) = incl δ := by
  have ht : f realTrace = incl wittTrace := (f_integral integralTrace).trans (congrArg incl trace)
  rw [map_sub, map_ofNat, ht, δ, map_sub, map_ofNat]

theorem delta_fixed : integerFrob δ = δ := by
  rw [δ, ← trace, map_sub, map_ofNat, wittMap_fixed]

theorem delta_residue : residue δ ≠ 0 := by
  let w := FortyOneIntegral.residueRoot
  have hw : IsPrimitiveRoot w 41 := FortyOneIntegral.residue_primitive
  have hi : w^34 = (w^7)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add]
    exact hw.pow_eq_one
  have hz := hw.pow_of_coprime 7 (by decide)
  rw [δ, wittTrace, map_sub, map_ofNat, map_add, map_pow, map_pow]
  change 2 - (w^7 + w^34) ≠ 0
  rw [hi]
  exact FortyOneBranches.delta_ne_zero (hz.ne_zero (by decide)) (hz.ne_one (by decide))

private theorem incl_injective : Function.Injective incl :=
  (AdjoinRoot.of phi).injective.comp (IsFractionRing.injective W Unramified)

private theorem f_constant (b : Branch) :
    f (scale b realTrace ^ 2 * ratioSquared realTrace) = incl (beta b)^2 := by
  have hb : incl (beta b) = FortyOneCurves.localBeta b := by
    rw [FortyOneCurves.localBeta_formula, RingHom.comp_apply,
      FortyOneWittPoints.beta_value, FortyOneCurves.map_beta, map_pow]
    rfl
  rw [hb, FortyOneCurves.localBeta_square]
  change f _ = (FortyOneBases.baseMap (FortyOneCurves.globalD b) : Ambient)
  rw [FortyOneCurves.globalD_realMap]
  rfl

/-- Clear the denominators of a real point. Conversely, a local
parameter for these numerators represents that same real point. -/
private theorem scaled (b : Branch) {u : ℤ} {X Y : W} {A B : F} (hu : u ≠ 0)
    (curve : B^2 = A^7 + scale b realTrace ^ 2 * ratioSquared realTrace)
    (hx : f A = incl X / (u:Ambient)^2) (hy : f B = incl Y / (u:Ambient)^7) :
    Y^2 = X^7 + beta b ^ 2 * (u:W)^14 ∧
      ∀ t : W, t ≠ 0 → (X-origin b*(u:W)^2)*t^2 = (u:W)^2 →
        Y*t^7 = (u:W)^7*S b t → RealParameter b t := by
  have nz : (u:Ambient) ≠ 0 := Int.cast_ne_zero.mpr hu
  constructor
  · apply incl_injective
    have H := congrArg f curve
    rw [map_pow, map_add, map_pow, f_constant, hx, hy] at H
    rw [map_pow, map_add, map_pow, map_mul, map_pow, map_pow, map_intCast]
    field_simp at H
    linear_combination H
  · intro t ht xt yt
    refine Or.inr ⟨ht,A,B,by rw [curve, add_sub_cancel_right],?_,?_⟩
    · change (f A - incl (origin b))*incl t ^ 2 = 1
      have h := congrArg incl xt
      simp only [map_mul, map_sub, map_pow, map_intCast] at h
      rw [hx]
      field_simp
      linear_combination h
    · change f B * incl t ^ 7 = _
      have h := congrArg incl yt
      simp only [map_mul, map_pow, map_intCast] at h
      rw [hy]
      field_simp
      linear_combination h

private theorem unscaled (b : Branch) {X Y : W} {A B : F}
    (curve : B^2 = A^7 + scale b realTrace ^ 2 * ratioSquared realTrace)
    (hx : f A = incl X) (hy : f B = incl Y) :
    Y^2 = X^7 + beta b ^ 2 ∧
      ∀ t : W, t ≠ 0 → (X-origin b)*t^2 = 1 → Y*t^7 = S b t → RealParameter b t := by
  simpa only [Int.cast_one, one_pow, mul_one, one_mul] using
    scaled b (u:=1) (X:=X) (Y:=Y) one_ne_zero curve
      (by rw [Int.cast_one, one_pow, div_one, hx]) (by rw [Int.cast_one, one_pow, div_one, hy])

private theorem int_residue {n : ℤ} (hn : ¬ (7:ℤ) ∣ n) : residue (n:W)^6 = 1 := by
  have nz : (n:ZMod 7) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd n 7).mp hn
  have unit : (n:ZMod 7)^6 = 1 := ZMod.pow_card_sub_one_eq_one nz
  rw [map_intCast]
  simpa only [map_intCast, map_pow, map_one] using congrArg (algebraMap (ZMod 7) K) unit

private theorem inverse {n : ℤ} (hn : ¬ (7:ℤ) ∣ n) :
    ∃ z : W, (n:W)*z = 1 ∧ integerFrob z = z ∧ residue z ^ 6 = 1 ∧ incl z = (n:Ambient)⁻¹ := by
  have r := int_residue hn
  have unit : IsUnit (n:W) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    change residue (n:W) ≠ 0
    intro h
    simp [h] at r
  let z : W := ↑unit.unit⁻¹
  have h : (n:W)*z = 1 := unit.unit.mul_inv
  refine ⟨z,h,?_,?_,?_⟩
  · apply unit.mul_left_cancel
    have hf := congrArg integerFrob h
    rw [map_mul, map_one, map_intCast] at hf
    exact hf.trans h.symm
  · rw [← one_mul (residue z ^ 6), ← r, ← mul_pow, ← map_mul, h, map_one, one_pow]
    exact r.symm
  · apply eq_inv_of_mul_eq_one_right
    rw [← map_intCast incl, ← map_mul, h, map_one]

private theorem difference_unit {a b : ℤ} (hs : (49:ℤ) ∣ a+b) (hp : ¬ (7:ℤ) ∣ a*b) :
    ¬ (7:ℤ) ∣ a-b := by
  intro hd
  have h : (7:ℤ) ∣ 2*a := by
    rw [show 2*a = (a+b)+(a-b) by ring]
    exact dvd_add ((by decide : (7:ℤ) ∣ 49).trans hs) hd
  have ha := ((by norm_num : Prime (7:ℤ)).dvd_or_dvd h).resolve_left (by decide)
  exact hp (dvd_mul_of_dvd_left ha _)

private theorem infinity (b : Branch) (hb : b ≠ .axis) {X : W} {A B : F} {u n d : ℤ}
    (hu : u ≠ 0) (h7 : (7:ℤ) ∣ u) (hn : ¬ (7:ℤ) ∣ n) (hd : ¬ (7:ℤ) ∣ d)
    (fx : integerFrob X = X)
    (curve : B^2 = A^7 + scale b realTrace ^ 2 * ratioSquared realTrace)
    (hx : f A = incl X / (u:Ambient)^2)
    (hy : f B = (n:Ambient)*(d:Ambient)⁻¹ / (u:Ambient)^7) :
    ∃ (t r : W) (m : ℕ), Pair b t 0 r m (residue r) := by
  obtain ⟨z,_,fz,rz,iz⟩ := inverse hd
  let Y := (n:W)*z
  have fy : integerFrob Y = Y := by simp only [Y, map_mul, map_intCast, fz]
  have ry : residue Y ^ 6 = 1 := by
    dsimp only [Y]
    rw [map_mul, mul_pow, int_residue hn, rz, mul_one]
  obtain ⟨hc,real⟩ := scaled b (Y:=Y) hu curve hx (by
    dsimp only [Y]
    rw [map_mul, map_intCast, iz, hy])
  obtain ⟨m,r,t,hm,hr,rr,ft,nt,xt,yt⟩ := FortyOneInfinity.parameter b fx fy hu h7 hc ry
  refine ⟨t,r,m,hm,by rw [sub_zero, hr],ft,map_zero _,rr,?_,real _ nt xt yt,Or.inl rfl⟩
  rintro i (rfl | rfl | rfl) <;> cases b <;> simp_all only [ne_eq, not_true_eq_false,
    tangent, map_zero] <;> norm_num

theorem unramified {a b u : ℤ} {y : O} (hu : u ≠ 0)
    (h : FortyOneDescent.Unramified a b u y) :
    ∃ (t r : W) (m : ℕ), Pair .unramified t 0 r m (residue r) := by
  obtain ⟨_,hs,h7,hp,_,_,curve⟩ := h
  have hn : ¬ (7:ℤ) ∣ 41^3*(a-b) := by
    intro he
    exact difference_unit hs hp (((by norm_num : Prime (7:ℤ)).dvd_or_dvd he).resolve_left
      (by decide))
  apply infinity .unramified (by intro e; cases e) hu h7 hn (by decide : ¬ (7:ℤ) ∣ 2)
    (wittMap_fixed y) curve
  · rw [map_div₀, map_pow, map_intCast, f_integral]
  · simp only [map_div₀, map_mul, map_pow, map_sub, map_ofNat, map_intCast,
      Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_ofNat]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem ramified {a b u : ℤ} {y : O} (hu : u ≠ 0)
    (h : FortyOneDescent.Ramified a b u y) :
    ∃ (t r : W) (m : ℕ), Pair .ramified t 0 r m (residue r) := by
  obtain ⟨_,hs,h7,hp,_,_,curve⟩ := h
  have hn : ¬ (7:ℤ) ∣ 64*(a-b) := by
    intro he
    exact difference_unit hs hp (((by norm_num : Prime (7:ℤ)).dvd_or_dvd he).resolve_left
      (by decide))
  have fx : integerFrob (4*wittMap y) = 4*wittMap y := by
    rw [map_mul, map_ofNat, wittMap_fixed]
  apply infinity .ramified (by intro e; cases e) hu h7 hn (by decide : ¬ (7:ℤ) ∣ 1) fx curve
  · rw [map_div₀, map_mul, map_ofNat, map_pow, map_intCast, f_integral, map_mul, map_ofNat]
  · simp only [map_div₀, map_mul, map_pow, map_sub, map_ofNat, map_intCast,
      Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_one, inv_one, mul_one]

private theorem axis_sign {a b u : ℤ} (hp : (49:ℤ) ∣ a*b) (hs : a+b = u^7) :
    ∃ ε : ℤ, ε^2 = 1 ∧ ((a:K)-b) = (ε:K)*(u:K)^7 := by
  have h : (a:K)+b = (u:K)^7 := by rw [← Int.cast_add, hs, Int.cast_pow]
  have hd := (by decide : (7:ℤ) ∣ 49).trans hp
  rcases (by norm_num : Prime (7:ℤ)).dvd_or_dvd hd with ha | hb
  · refine ⟨-1,by decide,?_⟩
    rw [← h, (CharP.intCast_eq_zero_iff K 7 a).mpr ha, Int.cast_neg, Int.cast_one]
    ring
  · refine ⟨1,by decide,?_⟩
    rw [← h, (CharP.intCast_eq_zero_iff K 7 b).mpr hb, Int.cast_one, one_mul, sub_zero, add_zero]

private theorem axis_depth {n : ℤ} (hn : n ≠ 0) (hd : (49:ℤ) ∣ n) :
    ∃ (m : ℕ) (q : W), 1 ≤ m ∧ (n:W) = 7^(m+1)*q ∧ residue q ^ 6 = 1 := by
  obtain ⟨v,hv⟩ := hd
  have he : n = 7*(7*v) := by rw [hv]; ring
  have nz : 7*v ≠ 0 := fun hz => hn (by rw [he, hz, mul_zero])
  obtain ⟨m,q,hm,hq,rq,_⟩ := FortyOneInfinity.integer_depth nz (dvd_mul_right 7 v)
  refine ⟨m,q,hm,?_,rq⟩
  rw [he, Int.cast_mul, Int.cast_ofNat, hq, pow_succ', mul_assoc]

private theorem axis_root {a b u : ℤ} {y : O} {U : W}
    (hn : a*b ≠ 0) (hp : (49:ℤ) ∣ a*b) (hs : a+b = u^7)
    (hq : FortyOneRealFactor.quadratic a b = y^7) (hu : (u:W)*U = 1) (ru : residue U ^ 6 = 1) :
    ∃ (m : ℕ) (c : W), 1 ≤ m ∧ (wittMap y * U^2)^7 = 1 - δ*7^(m+1)*c ∧
      residue c ^ 6 = 1 := by
  obtain ⟨m,q,hm,hq',rq⟩ := axis_depth hn hp
  have h : wittMap y ^ 7 = ((a:W)+b)^2 - δ * ((a*b:ℤ):W) := by
    rw [← map_pow, ← hq, δ]
    simp only [FortyOneRealFactor.quadratic, map_add, map_pow, map_mul, map_intCast, trace,
      Int.cast_mul]
    ring
  rw [← Int.cast_add, hs, Int.cast_pow, hq'] at h
  refine ⟨m,q*U^14,hm,?_,?_⟩
  · rw [mul_pow, h]
    calc
      _ = ((u:W)*U)^14 - δ*7^(m+1)*(q*U^14) := by ring
      _ = _ := by rw [hu, one_pow]
  · rw [map_mul, mul_pow, rq, map_pow, pow_right_comm (residue U) 14 6, ru, one_pow, mul_one]

set_option maxHeartbeats 600000 in
theorem axis {a b u : ℤ} {y : O} (hn : a*b ≠ 0) (h : FortyOneDescent.Axis a b u y) :
    ∃ (t t₀ r : W) (m : ℕ) (l : K), Pair .axis t t₀ r m l := by
  obtain ⟨_,hp,h7,hs,hq,curve⟩ := h
  obtain ⟨U,hu,fu,ru,iu⟩ := inverse h7
  obtain ⟨J,hj,fj,_,ij⟩ := inverse (by decide : ¬ (7:ℤ) ∣ 2)
  rw [Int.cast_ofNat] at hj ij
  obtain ⟨ε,he,re⟩ := axis_sign hp hs
  obtain ⟨m,c,hm,depth,hc⟩ := axis_root hn hp hs hq hu ru
  let v := wittMap y * U^2
  let Y := δ^4 * ((a:W)-b) * J * U^7
  let Y₀ := (ε:W) * δ^4 * J
  have fv : integerFrob v = v := by simp only [v, map_mul, map_pow, wittMap_fixed, fu]
  have fy : integerFrob Y = Y := by
    simp only [Y, map_mul, map_pow, map_sub, map_intCast, delta_fixed, fj, fu]
  have fy₀ : integerFrob Y₀ = Y₀ := by
    simp only [Y₀, map_mul, map_pow, map_intCast, delta_fixed, fj]
  have y₀ : Y₀*2 = (ε:W) * δ^4 := by
    dsimp only [Y₀]
    rw [mul_assoc, mul_comm J, hj, mul_one]
  have ry : residue Y = residue Y₀ := by
    have hU : (u:K)*residue U = 1 := by
      rw [← map_intCast residue, ← map_mul, hu, map_one]
    simp only [Y, Y₀, map_mul, map_pow, map_intCast, map_sub, re]
    calc
      _ = (ε:K)*residue δ ^ 4 * residue J * ((u:K)*residue U)^7 := by ring
      _ = _ := by rw [hU, one_pow, mul_one]
  have hA : f ((2-realTrace)*(y:F)/(u:F)^2) = incl (δ*v) := by
    rw [map_div₀, map_mul, f_delta, f_integral, map_pow, map_intCast]
    simp only [v, map_mul, map_pow, iu, div_eq_mul_inv, inv_pow, mul_assoc]
  have hB : f ((2-realTrace)^4*((a:F)-b)/(2*(u:F)^7)) = incl Y := by
    rw [map_div₀, map_mul, map_pow, f_delta]
    simp only [Y, map_mul, map_pow, map_sub, map_intCast, map_ofNat, ij, iu]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  obtain ⟨cy,py⟩ := unscaled .axis curve hA hB
  have eF : (ε:F)^2 = 1 := by rw [← Int.cast_pow, he, Int.cast_one]
  have ref := FortyOneBranches.axis_reference FortyOneDescent.real_delta_ne_zero eF
  have hB₀ : f ((ε:F)*(2-realTrace)^4/2) = incl Y₀ := by
    rw [map_div₀, map_mul, map_intCast, map_pow, f_delta, map_ofNat]
    simp only [Y₀, map_mul, map_pow, map_intCast, ij, div_eq_mul_inv]
  obtain ⟨cy₀,py₀⟩ := unscaled .axis ref f_delta hB₀
  have eW : (ε:W)^2 = 1 := by rw [← Int.cast_pow, he, Int.cast_one]
  obtain ⟨t,t₀,r,l,hr,hl,ft,ft₀,nt,nt₀,xt,yt,xt₀,yt₀,mom⟩ :=
    FortyOneAxis.parameter delta_fixed fv fy fy₀ delta_residue eW y₀ ry cy cy₀ depth hc
  exact ⟨t,t₀,r,m,l,hm,hr,ft,ft₀,hl,mom,py t nt xt yt,py₀ t₀ nt₀ xt₀ yt₀⟩

/-- Every primitive signed solution gives a pair on one translated disk.
Their difference has the required three moments with a common scalar. -/
theorem parameters {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^41+b^41=c^7) (hn : a*b*c ≠ 0) :
    ∃ (br : Branch) (t t₀ r : W) (m : ℕ) (l : K), Pair br t t₀ r m l := by
  obtain ⟨_,u,y,hu,_,h⟩ := FortyOneReduction.three_branches hg he hn
  rcases h with ax | un | ra
  · exact ⟨.axis, axis (left_ne_zero_of_mul hn) ax⟩
  · obtain ⟨t,r,m,hp⟩ := unramified hu un
    exact ⟨.unramified,t,0,r,m,residue r,hp⟩
  · obtain ⟨t,r,m,hp⟩ := ramified hu ra
    exact ⟨.ramified,t,0,r,m,residue r,hp⟩

#print axioms unramified
#print axioms ramified
#print axioms axis
#print axioms parameters

end
end Proofs.Beal.FortyOneNumerators
