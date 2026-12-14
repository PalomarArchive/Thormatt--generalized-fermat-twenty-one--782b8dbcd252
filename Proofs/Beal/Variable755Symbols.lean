module

public import Proofs.Beal.Variable755Witness
public import Proofs.Beal.Variable755Torsion
import Mathlib.Tactic

/-! # Detecting two independent fifth-power relations at three split places

The images of ζ₅ agree at the three places. The quotient of a unit
by its complex conjugate therefore gives the same symbol in every row.
The two adjusted witnesses give the rows (d,1), (1,d), (d,d) for a
primitive fifth root d. Comparing the rows forces both exponents to
be multiples of five.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Symbols
open NumberField Polynomial Variable755Field Variable755Witness
open Variable755Cubic (H V period map_period integral_u integral_v integral_w)
open Variable755Torsion (c c_prim ratio)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1000

local instance : Fact (Nat.Prime 1511) := ⟨by norm_num⟩
private abbrev P := ZMod 1511
private abbrev inc := algebraMap (𝓞 K) (𝓞 E)

private def av (r : P) := eval (period (r^5) H) (period (r^5) V) (r^151) A

private def bv (r : P) :=
  eval (period (r^5) V) (-1 - period (r^5) H - period (r^5) V) (r^151) A

private def aa (r : P) := av r * av (r^754)^4
private def bb (r : P) := bv r * bv (r^754)^4
private def d : P := 534^4

private abbrev Valid (r s t : P) : Prop :=
  r^755 = 1 ∧ (∀ i : Fin 755, 0 < i.val → r^i.val ≠ 1) ∧
  r^151 = 534 ∧ aa r ≠ 0 ∧ bb r ≠ 0 ∧ aa (r^754) ≠ 0 ∧ bb (r^754) ≠ 0 ∧
  aa r ^ 302 = s * aa (r^754) ^ 302 ∧ bb r ^ 302 = t * bb (r^754) ^ 302

private theorem first : Valid 915 d 1 := by decide +kernel
private theorem second : Valid 541 1 d := by decide +kernel
private theorem third : Valid 1234 d d := by decide +kernel

set_option backward.isDefEq.respectTransparency false in
private theorem place {r s t : P} (ok : Valid r s t) :
    ∃ f : 𝓞 E →+* P, f prim.toInteger = r := by
  have root : IsPrimitiveRoot r 755 := by
    refine IsPrimitiveRoot.mk_of_lt _ (by decide : 0 < 755) ok.1 ?_
    intro i hi hi'
    exact ok.2.1 ⟨i,hi'⟩ hi
  let f : 𝓞 E →ₐ[ℤ] P := prim.integralPowerBasis.lift r (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen,←minpoly.algebraMap_eq
      (show Function.Injective (algebraMap (𝓞 E) E) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ ζ) = 0
    rw [←show cyclotomic 755 ℤ = minpoly ℤ ζ from cyclotomic_eq_minpoly prim (by decide),
      aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact root.isRoot_cyclotomic (by decide))
  refine ⟨f.toRingHom,?_⟩
  rw [←prim.integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

private def bar (f : 𝓞 E →+* P) := f.comp c.toRingHom

private theorem bar_apply (f : 𝓞 E →+* P) :
    bar f prim.toInteger = (f prim.toInteger)^754 := by
  change f (c prim.toInteger) = _
  rw [c_prim,map_pow]

private theorem image_a (f : 𝓞 E →+* P) :
    f (inc α) = av (f prim.toInteger) := by
  simp only [α,map_eval,inc,integral_u,integral_v,integral_w,map_period,map_pow,av]

private theorem image_b (f : 𝓞 E →+* P) :
    f (inc β) = bv (f prim.toInteger) := by
  simp only [β,map_eval,inc,integral_u,integral_v,integral_w,map_period,map_pow,bv,
    map_sub,map_neg,map_one]

variable {a b : 𝓞 K} (ha : algebraMap (𝓞 K) (𝓞 E) a = c (algebraMap (𝓞 K) (𝓞 E) α))
    (hb : algebraMap (𝓞 K) (𝓞 E) b = c (algebraMap (𝓞 K) (𝓞 E) β))
    {m n : ℕ} {x : 𝓞 K} {e : (𝓞 K)ˣ}
    (eq : (α*a^4)^m * (β*b^4)^n = (e : 𝓞 K) * x^5)

include ha hb eq in
private theorem test (f : 𝓞 E →+* P) {r : P} (hr : f prim.toInteger = r)
    (nz : aa r ≠ 0) (nz' : bb r ≠ 0) :
    (aa r ^ 302)^m * (bb r ^ 302)^n = f (inc (e:𝓞 K)) ^ 302 := by
  have ma : f (inc (α*a^4)) = aa r := by
    simp only [map_mul,map_pow,image_a,hr]
    rw [ha]
    change av r * bar f (inc α)^4 = _
    rw [image_a,bar_apply,hr,aa]
  have mb : f (inc (β*b^4)) = bb r := by
    simp only [map_mul,map_pow,image_b,hr]
    rw [hb]
    change bv r * bar f (inc β)^4 = _
    rw [image_b,bar_apply,hr,bb]
  have h := congrArg (fun y => f (inc y)) eq
  change f (inc ((α*a^4)^m * (β*b^4)^n)) = f (inc ((e:𝓞 K) * x^5)) at h
  have image : f (inc ((α*a^4)^m * (β*b^4)^n)) =
      (f (inc (α*a^4)))^m * (f (inc (β*b^4)))^n := by
    simp only [map_mul,map_pow]
  rw [image,ma,mb] at h
  simp only [map_mul,map_pow] at h
  have nonzero : f (inc x) ≠ 0 := by
    intro zero
    rw [zero,zero_pow (by decide : (5:ℕ)≠0),mul_zero] at h
    exact mul_ne_zero (pow_ne_zero m nz) (pow_ne_zero n nz') h
  rw [pow_right_comm (aa r) 302,pow_right_comm (bb r) 302,←mul_pow,h,mul_pow,
    ←pow_mul (f (inc x)),ZMod.pow_card_sub_one_eq_one nonzero,mul_one]

include ha hb eq in
private theorem row {k : ℕ} (hk : inc (e:𝓞 K) ^ 302 =
    (prim.toInteger ^ 151)^k * (c (inc (e:𝓞 K))) ^ 302)
    {r s t : P} (ok : Valid r s t) : s^m*t^n = (534:P)^k := by
  obtain ⟨f,hf⟩ := place ok
  obtain ⟨_,_,hr,na,nb,ca,cb,sa,sb⟩ := ok
  have eq₁ := test ha hb eq f hf na nb
  have eq₂ := test ha hb eq (bar f) ((bar_apply f).trans (congrArg (·^754) hf)) ca cb
  have units := congrArg f hk
  simp only [map_pow,map_mul,hf,hr] at units
  change _ = (534:P)^k * (bar f (inc (e:𝓞 K)))^302 at units
  rw [sa,sb,mul_pow,mul_pow,mul_mul_mul_comm,eq₂,units] at eq₁
  have nz : bar f (inc (e:𝓞 K)) ≠ 0 := ((e.isUnit.map inc).map (bar f)).ne_zero
  exact mul_right_cancel₀ (pow_ne_zero _ nz) eq₁

/-- Any principal relation on the two adjusted factors has both
exponents divisible by five. -/
theorem independent (a b : 𝓞 K)
    (ha : algebraMap (𝓞 K) (𝓞 E) a = c (algebraMap (𝓞 K) (𝓞 E) α))
    (hb : algebraMap (𝓞 K) (𝓞 E) b = c (algebraMap (𝓞 K) (𝓞 E) β))
    {m n : ℕ} {x : 𝓞 K} {e : (𝓞 K)ˣ}
    (eq : (α*a^4)^m * (β*b^4)^n = (e : 𝓞 K) * x^5) : 5 ∣ m ∧ 5 ∣ n := by
  obtain ⟨k,hk⟩ := ratio e
  have r := row ha hb eq hk first
  have s := row ha hb eq hk second
  have t := row ha hb eq hk third
  rw [one_pow,mul_one] at r
  rw [one_pow,one_mul] at s
  have ord : orderOf d = 5 := orderOf_eq_prime (by decide) (by decide)
  have nz : d ≠ 0 := by decide
  constructor
  · rw [←ord,orderOf_dvd_iff_pow_eq_one]
    exact mul_right_cancel₀ (pow_ne_zero n nz) (by rw [one_mul]; exact t.trans s.symm)
  · rw [←ord,orderOf_dvd_iff_pow_eq_one]
    exact mul_left_cancel₀ (pow_ne_zero m nz) (by rw [mul_one]; exact t.trans r.symm)

#print axioms independent

end
end Proofs.Beal.Variable755Symbols
